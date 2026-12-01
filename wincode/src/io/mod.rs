//! [`Reader`] and [`Writer`] implementations.
use {
    crate::error::read_length_encoding_overflow,
    core::{
        mem::{self, MaybeUninit, transmute},
        ptr,
        slice::{from_raw_parts, from_raw_parts_mut},
    },
    thiserror::Error,
};

#[derive(Debug, Clone, Copy)]
#[repr(u8)]
pub enum BorrowKind {
    /// Borrowed from the call site, not extending past it.
    CallSite,
    /// Borrowed from the backing store, extending past the call site.
    Backing,
    /// Mutably borrowed from the backing store, extending past the call site.
    BackingMut,
}

impl BorrowKind {
    #[inline]
    pub const fn mask(self) -> u8 {
        1u8 << (self as u8)
    }
}

impl core::fmt::Display for BorrowKind {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            BorrowKind::CallSite => f.write_str("call-site scoped borrows"),
            BorrowKind::Backing => f.write_str("borrows extending past the call site"),
            BorrowKind::BackingMut => f.write_str("mutable borrows extending past the call site"),
        }
    }
}

#[derive(Error, Debug)]
pub enum ReadError {
    #[error("Attempting to read {0} bytes")]
    ReadSizeLimit(usize),
    #[error("Unsupported borrow operation: reader does not support {0}")]
    UnsupportedBorrow(BorrowKind),
    #[cfg(feature = "std")]
    #[error(transparent)]
    Io(#[from] std::io::Error),
}

pub type ReadResult<T> = core::result::Result<T, ReadError>;

#[cold]
pub const fn read_size_limit(len: usize) -> ReadError {
    ReadError::ReadSizeLimit(len)
}

#[inline(always)]
pub(super) const fn transpose<const N: usize, T>(
    src: &mut MaybeUninit<[T; N]>,
) -> &mut [MaybeUninit<T>; N] {
    unsafe { transmute(src) }
}

const INLINE_COPY_MAX: usize = 16;

/// Dynamic-length copies on Solana wire types are mostly 1–16 bytes, where a libc
/// `memcpy` call costs more than the copy itself; those lengths are copied inline.
#[inline(always)]
pub(crate) unsafe fn copy_bytes(src: *const u8, dst: *mut u8, len: usize) {
    unsafe {
        match len {
            0 => {}
            1..=3 => copy_up_to_three_bytes(src, dst, len),
            4..=7 => copy_as_two_overlapping::<u32>(src, dst, len),
            8..=INLINE_COPY_MAX => copy_as_two_overlapping::<u64>(src, dst, len),
            _ => ptr::copy_nonoverlapping(src, dst, len),
        }
    }
}

// The caller guarantees `size_of::<T>() <= len <= 2 * size_of::<T>()`, so the two
// words cover `len` exactly and `tail` cannot underflow.
#[allow(clippy::arithmetic_side_effects)]
#[inline(always)]
unsafe fn copy_as_two_overlapping<T: Copy>(src: *const u8, dst: *mut u8, len: usize) {
    let tail = len - mem::size_of::<T>();
    unsafe {
        let head = src.cast::<T>().read_unaligned();
        let last = src.add(tail).cast::<T>().read_unaligned();
        dst.cast::<T>().write_unaligned(head);
        dst.add(tail).cast::<T>().write_unaligned(last);
    }
}

// The caller guarantees `1 <= len <= 3`.
#[allow(clippy::arithmetic_side_effects)]
#[inline(always)]
unsafe fn copy_up_to_three_bytes(src: *const u8, dst: *mut u8, len: usize) {
    let (mid, last) = (len / 2, len - 1);
    unsafe {
        let (a, b, c) = (*src, *src.add(mid), *src.add(last));
        *dst = a;
        *dst.add(mid) = b;
        *dst.add(last) = c;
    }
}

/// Trait for structured reading of bytes from a source into potentially uninitialized memory.
///
/// # Borrowing semantics
/// - Only implement [`Reader::take_borrowed`] or [`Reader::take_borrowed_mut`] for sources
///   where stable borrows into the backing storage are possible.
/// - Callers should prefer [`Reader::copy_into_slice`] or `take_*` methods to remain
///   compatible with readers that don't support borrowing, if possible.
/// - Returns [`ReadError::UnsupportedBorrow`] for readers that do not support borrowing.
///
/// # Performance
///
/// The default [`Reader::copy_into_uninit_slice`] implementation initializes
/// the destination before delegating to [`Reader::copy_into_slice`].
/// Implementors that can safely write directly into `MaybeUninit<u8>` storage
/// should override it to avoid this initialization. Such overrides must still
/// initialize every destination byte before returning `Ok(())`.
///
/// # Safety
///
/// Implementors must ensure that:
///
/// - If `copy_into_uninit_slice` returns `Ok(())`, every element of the
///   destination has been initialized.
/// - All safe methods uphold Rust's validity, aliasing, and lifetime rules for
///   every safe input. Callers are not responsible for proving that destination
///   buffers do not overlap internal storage.
/// - References returned by borrowing methods remain valid for their documented
///   lifetimes.
/// - Any unchecked reader returned by `as_trusted_for` obeys that method's
///   documented bounds contract.
pub unsafe trait Reader<'a> {
    /// Borrow capabilities of this reader.
    ///
    /// A bitmask of [`BorrowKind`] values indicating which kinds of borrows are supported.
    ///
    /// Users of [`Reader`] can call [`Reader::supports_borrow`] to check if a borrow kind
    /// is supported.
    const BORROW_KINDS: u8 = 0;

    /// Checks if this reader supports the given borrow kind.
    ///
    /// # Examples
    /// ```
    /// # use wincode::io::{Reader, BorrowKind, Cursor};
    /// #
    /// let reader = [1, 2, 3, 4, 5];
    /// assert!(reader.as_slice().supports_borrow(BorrowKind::Backing));
    ///
    /// let mut reader = [1, 2, 3, 4, 5];
    /// assert!(reader.as_mut_slice().supports_borrow(BorrowKind::BackingMut));
    ///
    /// let reader = Cursor::new([1, 2, 3, 4, 5]);
    /// assert!(reader.supports_borrow(BorrowKind::CallSite));
    /// assert!(!reader.supports_borrow(BorrowKind::Backing));
    /// ```
    #[inline]
    fn supports_borrow(&self, kind: BorrowKind) -> bool {
        Self::BORROW_KINDS & kind.mask() != 0
    }

    /// Return exactly `N` bytes as `[u8; N]` and advance by `N`.
    ///
    /// Errors if fewer than `N` bytes are available.
    #[inline(always)]
    fn take_array<const N: usize>(&mut self) -> ReadResult<[u8; N]> {
        let mut ar = MaybeUninit::<[u8; N]>::uninit();

        self.copy_into_uninit_slice(transpose(&mut ar))?;

        // SAFETY: `copy_into_uninit_slice` returned successfully, which guarantees
        // every element of `ar` was initialized.
        Ok(unsafe { ar.assume_init() })
    }

    /// Return the next byte and advance by `1`.
    ///
    /// Errors if the reader is exhausted.
    #[inline(always)]
    fn take_byte(&mut self) -> ReadResult<u8> {
        Ok(self.take_array::<1>()?[0])
    }

    /// Return a borrowed slice of exactly `len` bytes and advance
    /// the reader by `len`.
    ///
    /// The returned slice is tied to the reader's backing lifetime `'a`.
    /// This means the slice may outlive the borrow of the call, and is
    /// valid after the reader is dropped or reborrowed.
    ///
    /// This stronger guarantee is typically only possible for readers backed
    /// by stable storage (for example `&'a [u8]` or memory-mapped buffers).
    ///
    /// Prefer [`Reader::take_scoped`] unless you specifically require a slice
    /// that lives for `'a`. Prefer [`Reader::copy_into_slice`] if you ultimately
    /// intend to copy the slice.
    ///
    /// Errors if the reader cannot provide `len` bytes or does not support
    /// borrowing into stable storage that outlives the reader.
    #[expect(unused_variables)]
    fn take_borrowed(&mut self, len: usize) -> ReadResult<&'a [u8]> {
        Err(ReadError::UnsupportedBorrow(BorrowKind::Backing))
    }

    /// Return a mutably borrowed slice of exactly `len` bytes and advance
    /// the reader by `len`.
    ///
    /// The returned slice is tied to the reader's backing lifetime `'a`.
    /// This means the slice may outlive the borrow of the call, and is
    /// valid after the reader is dropped or reborrowed.
    ///
    /// This stronger guarantee is typically only possible for readers backed
    /// by stable storage (for example `&'a mut [u8]` or memory-mapped buffers).
    ///
    /// Errors if the reader cannot provide `len` bytes or does not support
    /// mutable borrowing into stable, mutable storage that outlives the reader.
    #[expect(unused_variables)]
    fn take_borrowed_mut(&mut self, len: usize) -> ReadResult<&'a mut [u8]> {
        Err(ReadError::UnsupportedBorrow(BorrowKind::BackingMut))
    }

    /// Return a call-site scoped slice of exactly `len` bytes and advance by `len`.
    ///
    /// The returned slice is tied to the borrow of `self`, meaning it is only
    /// valid while the current borrow of the reader is alive. Implementations
    /// are free to return slices backed by internal buffers or transient windows
    /// into the underlying source.
    ///
    /// Prefer [`Reader::copy_into_slice`] if you ultimately intend to copy the slice.
    ///
    /// Errors for readers that don't support call-site scoped borrowing.
    #[expect(unused_variables)]
    fn take_scoped(&mut self, len: usize) -> ReadResult<&[u8]> {
        Err(ReadError::UnsupportedBorrow(BorrowKind::CallSite))
    }

    /// Advance the parent by `n_bytes` and return a [`Reader`] that can elide bounds checks within
    /// that `n_bytes` window.
    ///
    /// Implementors must:
    /// - Arrange that the returned `Trusted` reader's methods operate within
    ///   that `n_bytes` window (it may buffer or prefetch arbitrarily).
    /// - Ensure that the returned reader either continues checking its bounds
    ///   normally or is backed by at least `n_bytes`; otherwise, return an error.
    ///
    /// Note:
    /// - `as_trusted_for` is intended for callers that know they will operate
    ///   within a fixed-size window and want to avoid intermediate bounds checks.
    ///
    /// # Safety
    ///
    /// The caller must ensure that, through the returned reader, they do not
    /// cause more than `n_bytes` bytes to be logically read or consumed
    /// without performing additional bounds checks.
    ///
    /// Concretely:
    /// - The total number of bytes accessed/consumed via the `Trusted` reader
    ///   (`copy_into_*`, `take_*`, etc.) must be **<= `n_bytes`**.
    ///
    /// Violating this is undefined behavior, because `Trusted` readers are
    /// permitted to elide bounds checks within the `n_bytes` window; reading past the
    /// `n_bytes` window may read past the end of the underlying buffer.
    #[expect(unused_variables)]
    #[inline(always)]
    unsafe fn as_trusted_for(&mut self, n_bytes: usize) -> ReadResult<impl Reader<'a>> {
        Ok(self)
    }

    /// Construct a trusted window for a sequence of length `len` and serialized
    /// element size `size`.
    ///
    /// Always prefer this over manual unchecked arithmetic.
    ///
    /// # Safety
    ///
    /// The caller must ensure that operations through the returned reader do not
    /// logically read or consume more than `len * size` bytes without performing
    /// additional bounds checks.
    ///
    /// See [`Reader::as_trusted_for`].
    #[inline]
    unsafe fn as_trusted_for_seq(
        &mut self,
        len: usize,
        size: usize,
    ) -> Result<impl Reader<'a>, crate::error::ReadError> {
        let Some(window) = len.checked_mul(size) else {
            return Err(read_length_encoding_overflow("usize::MAX"));
        };
        Ok(unsafe { self.as_trusted_for(window) }?)
    }

    /// Get a mutable reference to the [`Reader`].
    ///
    /// Useful in situations where one only has an `impl Reader<'de>` that
    /// needs to be passed to mulitple functions requiring `impl Reader<'de>`.
    ///
    /// Always prefer this over `&mut reader` to avoid recursive borrows.
    ///
    /// ```
    /// # use wincode::{io::Reader, ReadResult, config::Config, SchemaRead};
    /// # use core::mem::MaybeUninit;
    /// struct FooBar {
    ///     foo: u32,
    ///     bar: u32,
    /// }
    ///
    /// unsafe impl<'de, C: Config> SchemaRead<'de, C> for FooBar {
    ///     type Dst = Self;
    ///
    ///     fn read(mut reader: impl Reader<'de>, dst: &mut MaybeUninit<Self>) -> ReadResult<()> {
    ///         // `reader.by_ref()`; Good ✅
    ///         let foo = <u32 as SchemaRead<'de, C>>::get(reader.by_ref())?;
    ///         let bar = <u32 as SchemaRead<'de, C>>::get(reader)?;
    ///         dst.write(FooBar { foo, bar });
    ///         Ok(())
    ///     }
    /// }
    /// ```
    #[inline(always)]
    fn by_ref(&mut self) -> impl Reader<'a> {
        self
    }

    /// Attempts to copy and consume exactly `dst.len()` bytes.
    ///
    /// On success, exactly `dst.len()` bytes are consumed and every element of
    /// `dst` contains the corresponding byte. On error, some bytes may have been
    /// consumed; `dst` remains initialized, but its contents are unspecified.
    fn copy_into_slice(&mut self, dst: &mut [u8]) -> ReadResult<()>;

    /// Attempts to copy and consume exactly `dst.len()` bytes into potentially
    /// uninitialized storage.
    ///
    /// On success, exactly `dst.len()` bytes are consumed and every element of
    /// `dst` is initialized. On error, some bytes may have been consumed; the
    /// initialization state and contents of `dst` are unspecified.
    ///
    /// The default implementation initializes the destination before calling
    /// [`Reader::copy_into_slice`]. Implementations may override it to write directly
    /// into uninitialized storage.
    ///
    /// # Implementor requirements
    ///
    /// Before returning `Ok(())`, implementations must initialize every element of
    /// `dst`. This postcondition is required for soundness. Methods such as `take_array`
    /// treat the entire destination as initialized after `Ok(())`.
    /// Returning `Ok(())` while any destination byte remains uninitialized may cause undefined behavior.
    #[inline(always)]
    fn copy_into_uninit_slice(&mut self, dst: &mut [MaybeUninit<u8>]) -> ReadResult<()> {
        dst.fill(MaybeUninit::new(0));
        // SAFETY: Every element is initialized with a valid `u8`, and
        // `MaybeUninit<u8>` has the same layout as `u8`.
        let dst = unsafe { transmute::<&mut [MaybeUninit<u8>], &mut [u8]>(dst) };
        self.copy_into_slice(dst)
    }

    /// Attempts to copy and consume exactly `size_of::<T>()` bytes from the
    /// [`Reader`] into `dst`.
    ///
    /// # Safety
    ///
    /// - The caller must ensure that, if this method returns `Ok(())`, the bytes
    ///   copied into `dst` form a valid representation of `T` before `dst` is
    ///   treated as initialized. This includes all validity and provenance
    ///   requirements of `T`.
    /// - The caller must ensure that the memory occupied by `dst` does not overlap
    ///   the source bytes accessed by the reader.
    #[inline]
    unsafe fn copy_into_t<T>(&mut self, dst: &mut MaybeUninit<T>) -> ReadResult<()> {
        // SAFETY: `dst` provides `size_of::<T>()` contiguous writable bytes, and
        // `MaybeUninit<u8>` has alignment 1.
        let dst = unsafe {
            from_raw_parts_mut(dst.as_mut_ptr().cast::<MaybeUninit<u8>>(), size_of::<T>())
        };
        self.copy_into_uninit_slice(dst)
    }

    /// Attempts to copy and consume exactly `dst.len() * size_of::<T>()` bytes
    /// from the [`Reader`] into `dst`.
    ///
    /// # Safety
    ///
    /// - The caller must ensure that, if this method returns `Ok(())`, each
    ///   consecutive `size_of::<T>()` byte region copied into `dst` forms a valid
    ///   representation of `T` before the elements are treated as initialized.
    ///   This includes all validity and provenance requirements of `T`.
    /// - The caller must ensure that the memory occupied by `dst` does not overlap
    ///   the source bytes accessed by the reader.
    #[inline]
    unsafe fn copy_into_slice_t<T>(&mut self, dst: &mut [MaybeUninit<T>]) -> ReadResult<()> {
        let len = size_of_val(dst);
        // SAFETY: `dst` provides `size_of_val(dst)` contiguous writable bytes,
        // and `MaybeUninit<u8>` has alignment 1.
        let dst = unsafe { from_raw_parts_mut(dst.as_mut_ptr().cast::<MaybeUninit<u8>>(), len) };
        self.copy_into_uninit_slice(dst)
    }
}

unsafe impl<'a, R: Reader<'a> + ?Sized> Reader<'a> for &mut R {
    const BORROW_KINDS: u8 = R::BORROW_KINDS;

    #[inline(always)]
    fn supports_borrow(&self, kind: BorrowKind) -> bool {
        (**self).supports_borrow(kind)
    }

    #[inline(always)]
    fn by_ref(&mut self) -> impl Reader<'a> {
        &mut **self
    }

    #[inline(always)]
    fn take_array<const N: usize>(&mut self) -> ReadResult<[u8; N]> {
        (*self).take_array()
    }

    #[inline(always)]
    fn take_scoped(&mut self, len: usize) -> ReadResult<&[u8]> {
        (*self).take_scoped(len)
    }

    #[inline(always)]
    fn take_borrowed(&mut self, len: usize) -> ReadResult<&'a [u8]> {
        (*self).take_borrowed(len)
    }

    #[inline(always)]
    fn take_borrowed_mut(&mut self, len: usize) -> ReadResult<&'a mut [u8]> {
        (*self).take_borrowed_mut(len)
    }

    #[inline(always)]
    fn take_byte(&mut self) -> ReadResult<u8> {
        (*self).take_byte()
    }

    #[inline(always)]
    unsafe fn as_trusted_for(&mut self, n_bytes: usize) -> ReadResult<impl Reader<'a>> {
        unsafe { (*self).as_trusted_for(n_bytes) }
    }

    #[inline(always)]
    unsafe fn as_trusted_for_seq(
        &mut self,
        len: usize,
        size: usize,
    ) -> Result<impl Reader<'a>, crate::error::ReadError> {
        unsafe { (*self).as_trusted_for_seq(len, size) }
    }

    #[inline(always)]
    fn copy_into_slice(&mut self, dst: &mut [u8]) -> ReadResult<()> {
        (*self).copy_into_slice(dst)
    }

    #[inline(always)]
    fn copy_into_uninit_slice(&mut self, dst: &mut [MaybeUninit<u8>]) -> ReadResult<()> {
        (*self).copy_into_uninit_slice(dst)
    }

    #[inline(always)]
    unsafe fn copy_into_t<T>(&mut self, dst: &mut MaybeUninit<T>) -> ReadResult<()> {
        unsafe { (*self).copy_into_t(dst) }
    }

    #[inline(always)]
    unsafe fn copy_into_slice_t<T>(&mut self, dst: &mut [MaybeUninit<T>]) -> ReadResult<()> {
        unsafe { (*self).copy_into_slice_t(dst) }
    }
}

#[derive(Error, Debug)]
pub enum WriteError {
    #[error("Attempting to write {0} bytes")]
    WriteSizeLimit(usize),
    #[cfg(feature = "std")]
    #[error(transparent)]
    Io(#[from] std::io::Error),
}

#[cold]
const fn write_size_limit(len: usize) -> WriteError {
    WriteError::WriteSizeLimit(len)
}

pub type WriteResult<T> = core::result::Result<T, WriteError>;

/// Trait for structured writing of bytes into a source of potentially uninitialized memory.
pub trait Writer {
    /// Get a mutable reference to the [`Writer`].
    ///
    /// Useful in situations where one has an `impl Writer` that
    /// needs to be passed to mulitple functions requiring `impl Writer`.
    ///
    /// Always prefer this over `&mut writer` to avoid recursive borrows.
    ///
    /// ```
    /// # use wincode::{io::Writer, WriteResult, config::Config, SchemaWrite};
    /// # use core::mem::MaybeUninit;
    /// struct FooBar {
    ///     foo: u32,
    ///     bar: u32,
    /// }
    ///
    /// unsafe impl<C: Config> SchemaWrite<C> for FooBar {
    ///     type Src = Self;
    /// #
    /// #    fn size_of(src: &Self::Src) -> WriteResult<usize> {
    /// #        let foo = <u32 as SchemaWrite<C>>::size_of(&src.foo)?;
    /// #        let bar = <u32 as SchemaWrite<C>>::size_of(&src.bar)?;
    /// #        Ok(foo + bar)
    /// #    }
    ///
    ///     fn write(mut writer: impl Writer, src: &Self::Src) -> WriteResult<()> {
    ///         // `writer.by_ref()`; Good ✅
    ///         let foo = <u32 as SchemaWrite<C>>::write(writer.by_ref(), &src.foo)?;
    ///         let bar = <u32 as SchemaWrite<C>>::write(writer, &src.bar)?;
    ///         Ok(())
    ///     }
    /// }
    /// ```
    #[inline(always)]
    fn by_ref(&mut self) -> impl Writer {
        self
    }

    /// Finalize the writer by performing any required cleanup or flushing.
    ///
    /// # Regarding trusted writers
    ///
    /// Trusted writers are not guaranteed to live as long as the parent [`Writer`] that
    /// created them, and are typically short-lived. wincode will call `finish` after
    /// trusted writers have completed their work, so they may rely on `finish` perform
    /// local cleanup when needed. Importantly, trusted writers must not perform actions
    /// that would invalidate the parent [`Writer`].
    ///
    /// For example, a file writer may buffer internally and delegate to trusted
    /// sub-writers with their own buffers. These trusted writers should not close
    /// the underlying file descriptor or other parent-owned resources, as that would
    /// invalidate the parent writer.
    fn finish(&mut self) -> WriteResult<()> {
        Ok(())
    }

    /// Write exactly `src.len()` bytes from the given `src` into the writer.
    fn write(&mut self, src: &[u8]) -> WriteResult<()>;

    /// Advance the parent by `n_bytes` and return a [`Writer`] that can elide bounds checks within
    /// that `n_bytes` window.
    ///
    /// Implementors must:
    /// - Ensure that either at least `n_bytes` bytes are available backing the
    ///   returned writer, or return an error.
    /// - Arrange that the returned `Trusted` writer's methods operate within
    ///   that `n_bytes` window (it may buffer or prefetch arbitrarily).
    ///
    /// Note:
    /// - `as_trusted_for` is intended for callers that know they will operate
    ///   within an exact-size window and want to avoid intermediate bounds checks.
    ///
    /// # Safety
    ///
    /// The caller must treat the returned writer as having exclusive access to
    /// exactly `n_bytes` bytes of **uninitialized** output space in the parent,
    /// and must:
    ///
    /// - Ensure that no write performed through the `Trusted` writer can
    ///   address memory outside of that `n_bytes` window.
    /// - In case the caller does not return an error, ensure that, before the
    ///   `Trusted` writer is finished or the parent writer is used again,
    ///   **every byte** in that `n_bytes` window has been initialized at least
    ///   once via the `Trusted` writer.
    /// - In case the caller does not return an error, call [`Writer::finish`]
    ///   on the `Trusted` writer when writing is complete and before the parent
    ///   writer is used again.
    ///
    /// Concretely:
    /// - All writes performed via the `Trusted` writer (`write`, `write_t`,
    ///   `write_slice_t`, etc.) must stay within the `[0, n_bytes)` region of
    ///   the reserved space.
    /// - It is permitted to overwrite the same bytes multiple times, but if the
    ///   caller returns no error, the union of all bytes written must cover the
    ///   entire `[0, n_bytes)` window.
    ///
    /// Violating this is undefined behavior, because:
    /// - `Trusted` writers are permitted to elide bounds checks within the
    ///   `n_bytes` window; writing past the window may write past the end of
    ///   the underlying destination.
    /// - Failing to initialize all `n_bytes` without returning an error may
    ///   leave uninitialized memory in the destination that later safe code
    ///   assumes to be fully initialized.
    #[expect(unused_variables)]
    #[inline(always)]
    unsafe fn as_trusted_for(&mut self, n_bytes: usize) -> WriteResult<impl Writer> {
        /// Default trusted [`Writer`] wrapper used when an implementation does
        /// not provide a specialized [`Writer::as_trusted_for`].
        ///
        /// This wrapper intentionally does not implement [`Writer::finish`].
        /// The documentation for [`Writer::finish`] and the safety contract of
        /// [`Writer::as_trusted_for`] tell callers to call `finish` on trusted
        /// writers before using the parent writer again. Returning `Ok(self)`
        /// directly would make the trusted writer identical to the parent
        /// writer, so those callers would end up calling `finish` on the parent
        /// before they are done using it.
        ///
        /// Keeping `finish` on the wrapper as a no-op preserves the expectation
        /// that trusted writers are finalized after use without forcing an early
        /// `finish` call on the underlying parent writer.
        struct TrustedDefault<'a, W: ?Sized> {
            inner: &'a mut W,
        }

        impl<W: Writer + ?Sized> Writer for TrustedDefault<'_, W> {
            #[inline(always)]
            fn write(&mut self, src: &[u8]) -> WriteResult<()> {
                self.inner.write(src)
            }

            #[inline(always)]
            unsafe fn write_slice_t<T>(&mut self, src: &[T]) -> WriteResult<()> {
                unsafe { self.inner.write_slice_t(src) }
            }

            #[inline(always)]
            unsafe fn write_t<T: ?Sized>(&mut self, src: &T) -> WriteResult<()> {
                unsafe { self.inner.write_t(src) }
            }

            #[inline(always)]
            fn by_ref(&mut self) -> impl Writer {
                TrustedDefault { inner: self.inner }
            }

            #[inline(always)]
            unsafe fn as_trusted_for(&mut self, n_bytes: usize) -> WriteResult<impl Writer> {
                Ok(TrustedDefault { inner: self.inner })
            }

            #[inline(always)]
            fn finish(&mut self) -> WriteResult<()> {
                Ok(())
            }
        }

        Ok(TrustedDefault { inner: self })
    }

    /// Write `T` as bytes into the source.
    ///
    /// # Safety
    ///
    /// - `T` must be plain ol' data.
    #[inline]
    unsafe fn write_t<T: ?Sized>(&mut self, src: &T) -> WriteResult<()> {
        let src = unsafe { from_raw_parts((src as *const T).cast::<u8>(), size_of_val(src)) };
        self.write(src)?;
        Ok(())
    }

    /// Write `[T]` as bytes into the source.
    ///
    /// # Safety
    ///
    /// - `T` must be plain ol' data.
    #[inline]
    unsafe fn write_slice_t<T>(&mut self, src: &[T]) -> WriteResult<()> {
        let len = size_of_val(src);
        let src = unsafe { from_raw_parts(src.as_ptr().cast::<u8>(), len) };
        self.write(src)?;
        Ok(())
    }
}

impl<W: Writer + ?Sized> Writer for &mut W {
    #[inline(always)]
    fn by_ref(&mut self) -> impl Writer {
        &mut **self
    }

    #[inline(always)]
    fn finish(&mut self) -> WriteResult<()> {
        (*self).finish()
    }

    #[inline(always)]
    fn write(&mut self, src: &[u8]) -> WriteResult<()> {
        (*self).write(src)
    }

    #[inline(always)]
    unsafe fn as_trusted_for(&mut self, n_bytes: usize) -> WriteResult<impl Writer> {
        unsafe { (*self).as_trusted_for(n_bytes) }
    }

    #[inline(always)]
    unsafe fn write_t<T: ?Sized>(&mut self, src: &T) -> WriteResult<()> {
        unsafe { (*self).write_t(src) }
    }

    #[inline(always)]
    unsafe fn write_slice_t<T>(&mut self, src: &[T]) -> WriteResult<()> {
        unsafe { (*self).write_slice_t(src) }
    }
}

mod cursor;
pub mod slice;
#[cfg(feature = "std")]
pub mod std_read;
#[cfg(feature = "std")]
pub mod std_write;
#[cfg(feature = "alloc")]
mod vec;
pub use cursor::Cursor;
mod limit_reader;
#[cfg(test)]
pub(crate) mod test_util;
pub use limit_reader::*;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[allow(clippy::arithmetic_side_effects, clippy::cast_possible_truncation)]
    fn copy_bytes_matches_slice_copy_for_every_inline_length_and_alignment() {
        let src: [u8; 64] = core::array::from_fn(|i| i as u8 + 1);
        for len in 0..=INLINE_COPY_MAX + 8 {
            for src_offset in 0..8 {
                for dst_offset in 0..8 {
                    let mut dst = [0u8; 64];
                    unsafe {
                        copy_bytes(
                            src.as_ptr().add(src_offset),
                            dst.as_mut_ptr().add(dst_offset),
                            len,
                        )
                    };
                    assert_eq!(
                        &dst[dst_offset..dst_offset + len],
                        &src[src_offset..src_offset + len],
                        "len {len}, src offset {src_offset}, dst offset {dst_offset}"
                    );
                    let untouched = dst[..dst_offset].iter().chain(&dst[dst_offset + len..]);
                    assert!(
                        untouched.clone().all(|&b| b == 0),
                        "len {len} wrote outside its range"
                    );
                }
            }
        }
    }
}
