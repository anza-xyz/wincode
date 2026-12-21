//! This module provides specialized implementations of standard library collection types that
//! provide control over the length encoding (see [`SeqLen`](crate::len::SeqLen)), as well
//! as special case opt-in raw-copy overrides (see [`pod_wrapper!`]).
//!
//! # Examples
//! Raw byte vec with `UseIntLen<u16>` length encoding:
//!
//! ```
//! # #[cfg(all(feature = "alloc", feature = "derive"))] {
//! # use wincode::{containers, len::UseIntLen};
//! # use wincode_derive::{SchemaWrite, SchemaRead};
//! # use core::mem::size_of;
//! #[derive(SchemaWrite, SchemaRead, PartialEq, Debug)]
//! struct MyStruct {
//!     #[wincode(with = "containers::Vec<_, UseIntLen<u16>>")]
//!     vec: Vec<u8>,
//! }
//!
//! let my_struct = MyStruct { vec: vec![1, 2, 3] };
//! let bytes = wincode::serialize(&my_struct).unwrap();
//! assert_eq!(bytes.len(), size_of::<u16>() + my_struct.vec.len() * size_of::<u8>());
//! assert_eq!(my_struct, wincode::deserialize(&bytes).unwrap());
//! # }
//! ```
//!
//! Vector with struct elements and `UseIntLen<u16>` length encoding:
//!
//! ```
//! # #[cfg(all(feature = "alloc", feature = "derive"))] {
//! # use wincode::{containers, len::UseIntLen};
//! # use wincode_derive::{SchemaWrite, SchemaRead};
//! # use core::mem::size_of;
//! #[derive(SchemaWrite, SchemaRead, PartialEq, Debug)]
//! struct Point {
//!     x: u64,
//!     y: u64,
//! }
//!
//! #[derive(SchemaWrite, SchemaRead, PartialEq, Debug)]
//! struct MyStruct {
//!     #[wincode(with = "containers::Vec<Point, UseIntLen<u16>>")]
//!     vec: Vec<Point>,
//! }
//!
//! let my_struct = MyStruct {
//!     vec: vec![Point { x: 1, y: 2 }, Point { x: 3, y: 4 }],
//! };
//! let bytes = wincode::serialize(&my_struct).unwrap();
//! assert_eq!(bytes.len(), size_of::<u16>() + my_struct.vec.len() * size_of::<Point>());
//! assert_eq!(my_struct, wincode::deserialize(&bytes).unwrap());
//! # }
//! ```
//!
//! # Keyed collections
//!
//! Map and set containers also take a [`DuplicateKeyPolicy`]. Default is
//! [`AllowDuplicateKeys`]; [`CheckUniqueKeys`] rejects a repeat instead:
//!
//! ```
//! # #[cfg(feature = "alloc")] {
//! # use std::collections::BTreeSet;
//! # use wincode::{Deserialize, ReadError, containers, len::BincodeLen};
//! let bytes = wincode::serialize(&vec![1u32, 1, 2]).unwrap();
//!
//! type Lenient = containers::BTreeSet<u32, BincodeLen>;
//! type Strict = containers::BTreeSet<u32, BincodeLen, containers::CheckUniqueKeys>;
//!
//! assert_eq!(Lenient::deserialize(&bytes).unwrap(), BTreeSet::from([1, 2]));
//! assert!(matches!(Strict::deserialize(&bytes), Err(ReadError::Custom(_))));
//! # }
//! ```
#[cfg(all(feature = "alloc", target_has_atomic = "ptr"))]
use alloc::sync::Arc as AllocArc;
use {
    crate::{
        TypeMeta,
        config::ConfigCore,
        error::{ReadResult, WriteResult},
        io::{Reader, Writer},
        len::SeqLen,
        schema::{SchemaRead, SchemaWrite, size_of_elem_iter, write_elem_iter},
    },
    core::{
        borrow::Borrow,
        marker::PhantomData,
        mem::{self, MaybeUninit},
        ptr,
    },
};
#[cfg(feature = "alloc")]
use {
    crate::{
        context,
        error::{read_length_encoding_overflow, write_length_encoding_overflow},
        schema::{
            SchemaReadContext, size_of_elem_slice, write_elem_iter_prealloc_check,
            write_elem_slice_prealloc_check,
        },
    },
    alloc::{
        boxed::Box as AllocBox,
        collections::{self, BTreeMap as AllocBTreeMap, BTreeSet as AllocBTreeSet},
        rc::Rc as AllocRc,
        string::String as AllocString,
        vec,
    },
};
#[cfg(feature = "std")]
use {
    core::hash::{BuildHasher, Hash},
    std::collections::{
        HashMap as StdHashMap, HashSet as StdHashSet, hash_map::RandomState as StdRandomState,
    },
};

/// A [`Vec`](std::vec::Vec) with a customizable length encoding.
#[cfg(feature = "alloc")]
pub struct Vec<T, Len>(PhantomData<Len>, PhantomData<T>);

/// A [`String`](std::string::String) with a customizable length encoding.
///
/// # Examples
///
/// ```
/// # #[cfg(all(feature = "alloc", feature = "derive"))] {
/// # use wincode::{containers, len::FixIntLen};
/// # use wincode_derive::{SchemaWrite, SchemaRead};
/// #[derive(SchemaWrite, SchemaRead, PartialEq, Debug)]
/// struct MyStruct {
///     #[wincode(with = "containers::String<FixIntLen<u32>>")]
///     name: String,
/// }
///
/// let my_struct = MyStruct { name: "abc".into() };
/// let bytes = wincode::serialize(&my_struct).unwrap();
/// assert_eq!(bytes, [3, 0, 0, 0, b'a', b'b', b'c']);
/// assert_eq!(my_struct, wincode::deserialize(&bytes).unwrap());
/// # }
/// ```
#[cfg(feature = "alloc")]
pub struct String<Len>(PhantomData<Len>);

/// A [`VecDeque`](std::collections::VecDeque) with a customizable length encoding.
#[cfg(feature = "alloc")]
pub struct VecDeque<T, Len>(PhantomData<Len>, PhantomData<T>);

/// A [`Box<[T]>`](std::boxed::Box) with a customizable length encoding.
///
/// # Examples
///
/// ```
/// # #[cfg(all(feature = "alloc", feature = "derive"))] {
/// # use wincode::{containers, len::UseIntLen};
/// # use wincode_derive::{SchemaWrite, SchemaRead};
/// # use core::{array, mem::size_of};
/// #[derive(SchemaWrite, SchemaRead, Clone, Copy, PartialEq, Debug)]
/// #[repr(transparent)]
/// struct Address([u8; 32]);
///
/// #[derive(SchemaWrite, SchemaRead, PartialEq, Debug)]
/// struct MyStruct {
///     #[wincode(with = "containers::Box<[Address], UseIntLen<u16>>")]
///     address: Box<[Address]>,
/// }
///
/// let my_struct = MyStruct {
///     address: vec![Address(array::from_fn(|i| i as u8)); 10].into_boxed_slice(),
/// };
/// let bytes = wincode::serialize(&my_struct).unwrap();
/// assert_eq!(bytes.len(), size_of::<u16>() + my_struct.address.len() * size_of::<Address>());
/// assert_eq!(my_struct, wincode::deserialize(&bytes).unwrap());
/// # }
/// ```
#[cfg(feature = "alloc")]
pub struct Box<T: ?Sized, Len>(PhantomData<T>, PhantomData<Len>);

#[cfg(feature = "alloc")]
/// Like [`Box`], for [`Rc`].
pub struct Rc<T: ?Sized, Len>(PhantomData<T>, PhantomData<Len>);

#[cfg(all(feature = "alloc", target_has_atomic = "ptr"))]
/// Like [`Box`], for [`Arc`].
pub struct Arc<T: ?Sized, Len>(PhantomData<T>, PhantomData<Len>);

/// Creates a wrapper type for a type that is represented by raw bytes and does not have any invalid
/// bit patterns.
///
/// By using `pod_wrapper!`, you are telling wincode that it can serialize and deserialize a type
/// with a single memcpy -- it wont pay attention to things like struct layout, endianness, or
/// anything else that would require validity or bit pattern checks. This is a very strong claim to
/// make, so be sure that your type adheres to those requirements.
///
/// Composable with sequence [`containers`](self) or compound types (structs, tuples) for
/// an optimized read/write implementation.
///
/// This can be useful outside of sequences as well, for example on newtype structs
/// containing byte arrays with `#[repr(transparent)]`.
///
/// ---
/// 💡 **Note:** as of `wincode` `0.2.0`, `pod_wrapper!` is no longer needed for types that wincode
/// can determine are "memcpy-safe".
///
/// This includes:
/// - [`u8`]
/// - [`[u8; N]`](prim@array)
/// - structs comprised of the above, and;
///     - annotated with `#[derive(SchemaWrite)]` or `#[derive(SchemaRead)]`, and;
///     - annotated with `#[repr(transparent)]` or `#[repr(C)]`.
///
/// Similarly, using built-in std collections like `Vec<T>` or `Box<[T]>` where `T` is one of the
/// above will also be automatically optimized.
///
/// You'll really only need to reach for [`pod_wrapper!`] when dealing with foreign types for which
/// you cannot derive `SchemaWrite` or `SchemaRead`. Or you're in a controlled scenario where you
/// explicitly want to avoid endianness or layout checks.
///
/// # Safety
///
/// - The type must allow any bit pattern (e.g., no `bool`s, no `char`s, etc.)
/// - If used on a compound type like a struct, all fields must be also be memcpy-able, its layout
///   must be guaranteed (via `#[repr(transparent)]` or `#[repr(C)]`), and the struct must not have
///   any padding.
/// - Must not contain references or pointers (includes types like `Vec` or `Box`).
///     - Note, you may use `pod_wrapper!` created types *inside* types like `Vec` or `Box`, e.g.,
///       `Vec<PodT>` or `Box<[PodT]>`, but using `pod_wrapper!` on the outer type is invalid.
///
/// # Examples
///
/// A repr-transparent newtype struct containing a byte array where you cannot derive `SchemaWrite`
/// or `SchemaRead`:
/// ```
/// # #[cfg(all(feature = "alloc", feature = "derive"))] {
/// # use wincode::containers;
/// # use wincode_derive::{SchemaWrite, SchemaRead};
/// # use serde::{Serialize, Deserialize};
/// # use std::array;
/// #[derive(Serialize, Deserialize, Clone, Copy)]
/// #[repr(transparent)]
/// struct Address([u8; 32]);
///
/// wincode::pod_wrapper! {
///     unsafe struct PodAddress(Address);
/// }
///
/// #[derive(Serialize, Deserialize, SchemaWrite, SchemaRead)]
/// struct MyStruct {
///     #[wincode(with = "PodAddress")]
///     address: Address
/// }
///
/// let my_struct = MyStruct {
///     address: Address(array::from_fn(|i| i as u8)),
/// };
/// let wincode_bytes = wincode::serialize(&my_struct).unwrap();
/// let bincode_bytes = bincode::serialize(&my_struct).unwrap();
/// assert_eq!(wincode_bytes, bincode_bytes);
/// # }
/// ```
#[macro_export]
macro_rules! pod_wrapper {
    ($(unsafe struct $name:ident($type:ty);)*) => {$(
        struct $name where $type: Copy + 'static;

        // SAFETY:
        // - By using `pod_wrapper`, user asserts that the type is zero-copy, given the contract of
        //   pod_wrapper:
        //   - The type's in‑memory representation is exactly its serialized bytes.
        //   - It can be safely initialized by memcpy (no validation, no endianness/layout work).
        //   - Does not contain references or pointers.
        unsafe impl<C: $crate::config::ConfigCore> $crate::config::ZeroCopy<C> for $name {}

        unsafe impl<C: $crate::config::ConfigCore> $crate::SchemaWrite<C> for $name {
            type Src = $type;

            const TYPE_META: $crate::TypeMeta = $crate::TypeMeta::Static {
                size: size_of::<$type>(),
                zero_copy: true,
            };

            #[inline]
            fn size_of(_: &$type) -> $crate::WriteResult<usize> {
                Ok(size_of::<$type>())
            }

            #[inline]
            fn write(mut writer: impl $crate::io::Writer, src: &$type) -> $crate::WriteResult<()> {
                unsafe {
                    Ok(writer.write_t(src)?)
                }
            }
        }

        unsafe impl<'de, C: $crate::config::ConfigCore> $crate::SchemaRead<'de, C> for $name {
            type Dst = $type;

            const TYPE_META: $crate::TypeMeta = $crate::TypeMeta::Static {
                size: size_of::<$type>(),
                zero_copy: true,
            };

            fn read(mut reader: impl $crate::io::Reader<'de>, dst: &mut core::mem::MaybeUninit<$type>) -> $crate::ReadResult<()> {
                unsafe {
                    Ok(reader.copy_into_t(dst)?)
                }
            }
        }
    )*}
}
pub use pod_wrapper;

#[cfg(feature = "alloc")]
unsafe impl<T, Len, C: ConfigCore> SchemaWrite<C> for Vec<T, Len>
where
    Len: SeqLen<C>,
    T: SchemaWrite<C>,
    T::Src: Sized,
{
    type Src = vec::Vec<T::Src>;

    #[inline(always)]
    fn size_of(src: &Self::Src) -> WriteResult<usize> {
        size_of_elem_slice::<T, Len, C>(src)
    }

    #[inline(always)]
    fn write(writer: impl Writer, src: &Self::Src) -> WriteResult<()> {
        write_elem_slice_prealloc_check::<T, Len, C>(writer, src)
    }
}

#[cfg(feature = "alloc")]
unsafe impl<'de, T, Len, C: ConfigCore> SchemaRead<'de, C> for Vec<T, Len>
where
    Len: SeqLen<C>,
    T: SchemaRead<'de, C>,
{
    type Dst = vec::Vec<T::Dst>;

    #[inline]
    fn read(mut reader: impl Reader<'de>, dst: &mut MaybeUninit<Self::Dst>) -> ReadResult<()> {
        let len = Len::read_prealloc_check::<T::Dst>(reader.by_ref())?;
        <vec::Vec<T>>::read_with_context(context::Len(len), reader, dst)?;
        Ok(())
    }
}

#[cfg(feature = "alloc")]
unsafe impl<Len, C: ConfigCore> SchemaWrite<C> for String<Len>
where
    Len: SeqLen<C>,
{
    type Src = AllocString;

    #[inline]
    fn size_of(src: &Self::Src) -> WriteResult<usize> {
        Len::write_bytes_needed(src.len())?
            .checked_add(src.len())
            .ok_or_else(|| write_length_encoding_overflow("usize::MAX"))
    }

    #[inline]
    fn write(mut writer: impl Writer, src: &Self::Src) -> WriteResult<()> {
        Len::prealloc_check::<u8>(src.len())?;
        Len::write(writer.by_ref(), src.len())?;
        writer.write(src.as_bytes())?;
        Ok(())
    }
}

#[cfg(feature = "alloc")]
unsafe impl<'de, Len, C: ConfigCore> SchemaRead<'de, C> for String<Len>
where
    Len: SeqLen<C>,
{
    type Dst = AllocString;

    #[inline]
    fn read(mut reader: impl Reader<'de>, dst: &mut MaybeUninit<Self::Dst>) -> ReadResult<()> {
        let len = Len::read_prealloc_check::<u8>(reader.by_ref())?;
        <AllocString as SchemaReadContext<C, _>>::read_with_context(context::Len(len), reader, dst)
    }
}

pub(crate) struct SliceDropGuard<T> {
    ptr: *mut MaybeUninit<T>,
    initialized_len: usize,
}

impl<T> SliceDropGuard<T> {
    pub(crate) fn new(ptr: *mut MaybeUninit<T>) -> Self {
        Self {
            ptr,
            initialized_len: 0,
        }
    }

    #[inline(always)]
    #[allow(clippy::arithmetic_side_effects)]
    pub(crate) fn inc_len(&mut self) {
        if mem::needs_drop::<T>() {
            self.initialized_len += 1;
        }
    }
}

impl<T> Drop for SliceDropGuard<T> {
    #[cold]
    fn drop(&mut self) {
        if mem::needs_drop::<T>() {
            unsafe {
                ptr::drop_in_place(ptr::slice_from_raw_parts_mut(
                    self.ptr.cast::<T>(),
                    self.initialized_len,
                ));
            }
        }
    }
}

/// Returns a mutable reference into the given Arc, without any check.
///
/// # Safety
///
/// If any other `Arc` or `Weak` pointers to the same allocation exist, then
/// they must not be dereferenced or have active borrows for the duration
/// of the returned borrow, and their inner type must be exactly the same as the
/// inner type of this Arc (including lifetimes). This is trivially the case if no
/// such pointers exist, for example immediately after `Arc::new`.
#[inline]
#[cfg(all(feature = "alloc", target_has_atomic = "ptr"))]
unsafe fn arc_get_mut_unchecked<T: ?Sized>(arc: &mut AllocArc<T>) -> &mut T {
    unsafe { &mut *AllocArc::as_ptr(arc).cast_mut() }
}

/// Returns a mutable reference into the given `Rc`,
/// without any check.
///
/// # Safety
///
/// If any other `Rc` or `Weak` pointers to the same allocation exist, then
/// they must not be dereferenced or have active borrows for the duration
/// of the returned borrow, and their inner type must be exactly the same as the
/// inner type of this Rc (including lifetimes). This is trivially the case if no
/// such pointers exist, for example immediately after `Rc::new`.
#[inline]
#[cfg(feature = "alloc")]
unsafe fn rc_get_mut_unchecked<T: ?Sized>(rc: &mut AllocRc<T>) -> &mut T {
    unsafe { &mut *AllocRc::as_ptr(rc).cast_mut() }
}

macro_rules! impl_heap_slice {
    ($container:ident => $target:ident, |$uninit:ident| $get_slice:expr) => {
        #[cfg(feature = "alloc")]
        unsafe impl<T, Len, C: ConfigCore> SchemaWrite<C> for $container<[T], Len>
        where
            Len: SeqLen<C>,
            T: SchemaWrite<C>,
            T::Src: Sized,
        {
            type Src = $target<[T::Src]>;

            #[inline(always)]
            fn size_of(src: &Self::Src) -> WriteResult<usize> {
                size_of_elem_slice::<T, Len, C>(src)
            }

            #[inline(always)]
            fn write(writer: impl Writer, src: &Self::Src) -> WriteResult<()> {
                write_elem_slice_prealloc_check::<T, Len, C>(writer, src)
            }
        }

        #[cfg(feature = "alloc")]
        unsafe impl<'de, T, Len, C: ConfigCore> SchemaRead<'de, C> for $container<[T], Len>
        where
            Len: SeqLen<C>,
            T: SchemaRead<'de, C>,
        {
            type Dst = $target<[T::Dst]>;

            #[inline(always)]
            fn read(
                mut reader: impl Reader<'de>,
                dst: &mut MaybeUninit<Self::Dst>,
            ) -> ReadResult<()> {
                let len = Len::read_prealloc_check::<T::Dst>(reader.by_ref())?;
                let $uninit = decode_into_container_t::<T, C, _>(
                    reader,
                    len,
                    $target::<[T::Dst]>::new_uninit_slice,
                    // The allocation is fresh and unshared, so unchecked mutable
                    // access to Rc/Arc storage is valid here.
                    |$uninit| $get_slice,
                )?;
                // SAFETY: The allocation has exactly `len` slots, and
                // `decode_into_container_t` initialized all of them on success.
                let container = unsafe { $uninit.assume_init() };
                dst.write(container);
                Ok(())
            }
        }
    };
}

impl_heap_slice!(Box => AllocBox, |uninit| uninit.as_mut());
impl_heap_slice!(Rc  => AllocRc,  |uninit| unsafe { rc_get_mut_unchecked(uninit) });
#[cfg(all(feature = "alloc", target_has_atomic = "ptr"))]
impl_heap_slice!(Arc => AllocArc, |uninit| unsafe { arc_get_mut_unchecked(uninit) });

#[cfg(feature = "alloc")]
unsafe impl<T, Len, C: ConfigCore> SchemaWrite<C> for VecDeque<T, Len>
where
    Len: SeqLen<C>,
    T: SchemaWrite<C>,
    T::Src: Sized,
{
    type Src = collections::VecDeque<T::Src>;

    #[inline(always)]
    fn size_of(value: &Self::Src) -> WriteResult<usize> {
        size_of_elem_iter::<T, Len, C>(value.iter())
    }

    #[inline(always)]
    fn write(mut writer: impl Writer, src: &Self::Src) -> WriteResult<()> {
        if let TypeMeta::Static {
            size,
            zero_copy: true,
        } = T::TYPE_META
        {
            #[allow(clippy::arithmetic_side_effects)]
            let needed =
                Len::write_bytes_needed_prealloc_check::<T::Src>(src.len())? + src.len() * size;
            // SAFETY: `needed` is the size of the encoded length plus the size of the items.
            // `Len::write` and `len` writes of `T::Src` will write `needed` bytes,
            // fully initializing the trusted window.
            let mut writer = unsafe { writer.as_trusted_for(needed) }?;

            Len::write(writer.by_ref(), src.len())?;
            let (front, back) = src.as_slices();
            // SAFETY:
            // - `T` is zero-copy eligible (no invalid bit patterns, no layout requirements, no endianness checks, etc.).
            // - `front` and `back` are valid non-overlapping slices.
            unsafe {
                writer.write_slice_t(front)?;
                writer.write_slice_t(back)?;
            }

            writer.finish()?;

            return Ok(());
        }

        write_elem_iter_prealloc_check::<T, Len, C>(writer, src.iter())
    }
}

#[cfg(feature = "alloc")]
unsafe impl<'de, T, Len, C: ConfigCore> SchemaRead<'de, C> for VecDeque<T, Len>
where
    Len: SeqLen<C>,
    T: SchemaRead<'de, C>,
{
    type Dst = collections::VecDeque<T::Dst>;

    #[inline(always)]
    fn read(reader: impl Reader<'de>, dst: &mut MaybeUninit<Self::Dst>) -> ReadResult<()> {
        // Leverage the contiguous read optimization of `Vec`.
        // From<Vec<T>> for VecDeque<T> is basically free.
        let vec = <Vec<T, Len>>::get(reader)?;
        dst.write(vec.into());
        Ok(())
    }
}

#[cfg(feature = "alloc")]
/// A [`BinaryHeap`](alloc::collections::BinaryHeap) with a customizable length encoding.
pub struct BinaryHeap<T, Len>(PhantomData<Len>, PhantomData<T>);

#[cfg(feature = "alloc")]
unsafe impl<T, Len, C: ConfigCore> SchemaWrite<C> for BinaryHeap<T, Len>
where
    Len: SeqLen<C>,
    T: SchemaWrite<C>,
    T::Src: Sized,
{
    type Src = collections::BinaryHeap<T::Src>;

    #[inline(always)]
    fn size_of(src: &Self::Src) -> WriteResult<usize> {
        size_of_elem_slice::<T, Len, C>(src.as_slice())
    }

    #[inline(always)]
    fn write(writer: impl Writer, src: &Self::Src) -> WriteResult<()> {
        write_elem_slice_prealloc_check::<T, Len, C>(writer, src.as_slice())
    }
}

#[cfg(feature = "alloc")]
unsafe impl<'de, T, Len, C: ConfigCore> SchemaRead<'de, C> for BinaryHeap<T, Len>
where
    Len: SeqLen<C>,
    T: SchemaRead<'de, C>,
    T::Dst: Ord,
{
    type Dst = collections::BinaryHeap<T::Dst>;

    #[inline(always)]
    fn read(reader: impl Reader<'de>, dst: &mut MaybeUninit<Self::Dst>) -> ReadResult<()> {
        let vec = <Vec<T, Len>>::get(reader)?;
        // Leverage the vec impl.
        dst.write(collections::BinaryHeap::from(vec));
        Ok(())
    }
}

/// How a keyed collection schema reacts when the encoded sequence repeats a key.
///
/// Default is [`AllowDuplicateKeys`]. See `HashMap` for an example.
pub trait DuplicateKeyPolicy: sealed::Sealed {
    /// Apply the policy to a detected key collision.
    fn check(collided: bool) -> ReadResult<()>;
}

mod sealed {
    pub trait Sealed {}
    impl Sealed for super::AllowDuplicateKeys {}
    impl Sealed for super::CheckUniqueKeys {}
}

/// A repeated key is left to the collection's own `insert` to resolve.
///
/// Which entry survives is impl dependent: maps overwrite the value but keep the first
/// key, sets keep the element already there. This matches `bincode` and `serde`.
pub struct AllowDuplicateKeys;

impl DuplicateKeyPolicy for AllowDuplicateKeys {
    #[inline(always)]
    fn check(_: bool) -> ReadResult<()> {
        Ok(())
    }
}

/// A repeated key aborts the read with
/// [`ReadError::Custom`](crate::error::ReadError::Custom).
///
/// Only constrains decoding; an already-keyed collection cannot encode a duplicate.
pub struct CheckUniqueKeys;

impl DuplicateKeyPolicy for CheckUniqueKeys {
    #[inline(always)]
    fn check(collided: bool) -> ReadResult<()> {
        if collided {
            return Err(crate::error::duplicate_key());
        }
        Ok(())
    }
}

/// Capacity to reserve for a sequence read: the decoded length, or, with the
/// `cap_unique_keys` marker, capped via [`crate::len::unique_key_capacity`] for
/// collections that key on a unique `$key`.
#[cfg(feature = "alloc")]
macro_rules! seq_capacity {
    ($key: ty, $len: expr) => {
        $len
    };
    ($key: ty, $len: expr, cap_unique_keys) => {
        $crate::len::unique_key_capacity::<$key>($len)
    };
}

#[cfg(feature = "alloc")]
pub(crate) use seq_capacity;

/// Read a length-prefixed sequence of key/value pairs into a map-like collection in `dst`.
///
/// `make` receives the decoded length and builds the collection; `insert` places one
/// entry and may fail the read (see [`DuplicateKeyPolicy::check`]).
#[cfg(feature = "alloc")]
#[inline]
pub(crate) fn read_kv_seq<'de, K, V, Len, C, M>(
    mut reader: impl Reader<'de>,
    dst: &mut MaybeUninit<M>,
    make: impl FnOnce(usize) -> M,
    mut insert: impl FnMut(&mut M, K::Dst, V::Dst) -> ReadResult<()>,
) -> ReadResult<()>
where
    C: ConfigCore,
    Len: SeqLen<C>,
    K: SchemaRead<'de, C>,
    V: SchemaRead<'de, C>,
{
    let len = Len::read_prealloc_check::<(K::Dst, V::Dst)>(reader.by_ref())?;

    macro_rules! read_entries {
        ($reader:expr) => {{
            let mut map = make(len);
            for _ in 0..len {
                // Read K and V separately; wincode cannot optimize for tuple memory
                // layout, so `(K, V)` decodes slower.
                let k = K::get($reader.by_ref())?;
                let v = V::get($reader.by_ref())?;
                insert(&mut map, k, v)?;
            }
            map
        }};
    }

    let map = if let (
        TypeMeta::Static { size: key_size, .. },
        TypeMeta::Static {
            size: value_size, ..
        },
    ) = (K::TYPE_META, V::TYPE_META)
    {
        let Some(el_size) = key_size.checked_add(value_size) else {
            return Err(read_length_encoding_overflow("usize::MAX"));
        };
        // SAFETY: `K::TYPE_META` and `V::TYPE_META` specify static sizes, so `len` reads of
        // `(K::Dst, V::Dst)` will consume `el_size * len` bytes, fully consuming the
        // trusted window.
        let mut reader = unsafe { reader.as_trusted_for_seq(len, el_size) }?;
        read_entries!(reader)
    } else {
        read_entries!(reader)
    };

    dst.write(map);
    Ok(())
}

/// Variant of [`read_kv_seq`] for collections of standalone elements rather than pairs.
#[cfg(feature = "alloc")]
#[inline]
pub(crate) fn read_elem_seq<'de, T, Len, C, S>(
    mut reader: impl Reader<'de>,
    dst: &mut MaybeUninit<S>,
    make: impl FnOnce(usize) -> S,
    mut insert: impl FnMut(&mut S, T::Dst) -> ReadResult<()>,
) -> ReadResult<()>
where
    C: ConfigCore,
    Len: SeqLen<C>,
    T: SchemaRead<'de, C>,
{
    let len = Len::read_prealloc_check::<T::Dst>(reader.by_ref())?;

    macro_rules! read_elems {
        ($reader:expr) => {{
            let mut set = make(len);
            for _ in 0..len {
                insert(&mut set, T::get($reader.by_ref())?)?;
            }
            set
        }};
    }

    let set = match T::TYPE_META {
        TypeMeta::Static { size, .. } => {
            // SAFETY: `T::TYPE_META` specifies a static size, so `len` reads of `T::Dst`
            // will consume `size * len` bytes, fully consuming the trusted window.
            let mut reader = unsafe { reader.as_trusted_for_seq(len, size) }?;
            read_elems!(reader)
        }
        TypeMeta::Dynamic => read_elems!(reader),
    };

    dst.write(set);
    Ok(())
}

/// Define a map container schema with a customizable length encoding and
/// [`DuplicateKeyPolicy`], plus the direct impls for `$target` as delegations.
macro_rules! map_container {
    // The default hasher lives in `std`, so a stateful container's parameter defaults
    // are only available there; `no_std` builds name every parameter explicitly.
    (@struct $(#[cfg($cfg:meta)])? $(#[doc = $doc:expr])* $name:ident<$($generic:ident),*>) => {
        $(#[doc = $doc])*
        $(#[cfg($cfg)])?
        pub struct $name<$($generic,)* Len, Dup = $crate::containers::AllowDuplicateKeys>(
            core::marker::PhantomData<($($generic,)* Len, Dup)>,
        );
    };
    (@struct $(#[cfg($cfg:meta)])? $(#[doc = $doc:expr])* $name:ident<$($generic:ident),*>, $state:ident = $state_default:ty) => {
        $(#[doc = $doc])*
        #[cfg(all($($cfg,)? feature = "std"))]
        pub struct $name<
            $($generic,)*
            Len,
            $state = $state_default,
            Dup = $crate::containers::AllowDuplicateKeys,
        >(core::marker::PhantomData<($($generic,)* Len, $state, Dup)>);
        $(#[doc = $doc])*
        #[cfg(all($($cfg,)? not(feature = "std")))]
        pub struct $name<$($generic,)* Len, $state, Dup = $crate::containers::AllowDuplicateKeys>(
            core::marker::PhantomData<($($generic,)* Len, $state, Dup)>,
        );
    };
    (
        $(#[cfg($cfg:meta)])?
        $(#[doc = $doc:expr])*

        $name:ident => $target:ident<$key:ident : $($constraint:path)|*, $value:ident
            $(, $state:ident : $($state_constraint:path)|* = $state_default:ty)?>,
        $with_capacity:expr
        $(, $cap_unique_keys:ident)?
    ) => {
        $crate::containers::map_container! {
            @struct $(#[cfg($cfg)])? $(#[doc = $doc])* $name<$key, $value> $(, $state = $state_default)?
        }

        $(#[cfg($cfg)])?
        unsafe impl<C: $crate::config::ConfigCore, $key, $value, Len, Dup $(, $state)?>
            $crate::SchemaWrite<C> for $name<$key, $value, Len $(, $state)?, Dup>
        where
            Len: $crate::len::SeqLen<C>,
            $key: $crate::SchemaWrite<C, Src: Sized>,
            $value: $crate::SchemaWrite<C, Src: Sized>,
            $($($state: $state_constraint,)*)?
        {
            type Src = $target<$key::Src, $value::Src $(, $state)?>;

            #[inline]
            #[allow(clippy::arithmetic_side_effects)]
            fn size_of(src: &Self::Src) -> $crate::WriteResult<usize> {
                let len = src.len();
                if let ($crate::TypeMeta::Static { size: key_size, .. },
                        $crate::TypeMeta::Static { size: value_size, .. }) =
                    (<$key as $crate::SchemaWrite<C>>::TYPE_META, <$value as $crate::SchemaWrite<C>>::TYPE_META)
                {
                    return Ok(Len::write_bytes_needed(len)? + (key_size + value_size) * len);
                }
                src.iter().try_fold(Len::write_bytes_needed(len)?, |acc, (k, v)| {
                    Ok::<_, $crate::WriteError>(acc + $key::size_of(k)? + $value::size_of(v)?)
                })
            }

            #[inline]
            fn write(mut writer: impl $crate::io::Writer, src: &Self::Src) -> $crate::WriteResult<()> {
                use $crate::io::Writer as _;

                let len = src.len();
                Len::prealloc_check::<($key::Src, $value::Src)>(len)?;

                macro_rules! write_entries {
                    ($w:expr) => {{
                        Len::write($w.by_ref(), len)?;
                        for (k, v) in src {
                            $key::write($w.by_ref(), k)?;
                            $value::write($w.by_ref(), v)?;
                        }
                    }};
                }

                if let ($crate::TypeMeta::Static { size: key_size, .. },
                        $crate::TypeMeta::Static { size: value_size, .. }) =
                    (<$key as $crate::SchemaWrite<C>>::TYPE_META, <$value as $crate::SchemaWrite<C>>::TYPE_META)
                {
                    #[allow(clippy::arithmetic_side_effects)]
                    let needed = Len::write_bytes_needed(len)? + (key_size + value_size) * len;
                    // SAFETY: `needed` covers the encoded length plus exactly `len` key/value
                    // pairs, and `src` yields exactly `src.len()` of them, so the trusted
                    // window is fully initialized.
                    let mut writer = unsafe { writer.as_trusted_for(needed) }?;
                    write_entries!(writer);
                    writer.finish()?;
                    return Ok(());
                }

                write_entries!(writer);
                Ok(())
            }
        }

        $(#[cfg($cfg)])?
        unsafe impl<'de, C: $crate::config::ConfigCore, $key, $value, Len, Dup $(, $state)?>
            $crate::SchemaRead<'de, C> for $name<$key, $value, Len $(, $state)?, Dup>
        where
            Len: $crate::len::SeqLen<C>,
            Dup: $crate::containers::DuplicateKeyPolicy,
            $key: $crate::SchemaRead<'de, C>,
            $value: $crate::SchemaRead<'de, C>,
            $($key::Dst: $constraint,)*
            $($($state: $state_constraint,)*)?
        {
            type Dst = $target<$key::Dst, $value::Dst $(, $state)?>;

            #[inline]
            fn read(
                reader: impl $crate::io::Reader<'de>,
                dst: &mut core::mem::MaybeUninit<Self::Dst>,
            ) -> $crate::ReadResult<()> {
                $crate::containers::read_kv_seq::<$key, $value, Len, C, _>(
                    reader,
                    dst,
                    // Reserve capacity, capped for unique keys; iteration still uses
                    // the decoded length.
                    |len| $with_capacity(
                        $crate::containers::seq_capacity!($key::Dst, len $(, $cap_unique_keys)?)
                        $(, <$state as Default>::default())?
                    ),
                    |map, k, v| Dup::check(map.insert(k, v).is_some()),
                )
            }
        }

        $(#[cfg($cfg)])?
        unsafe impl<C: $crate::config::Config, $key, $value $(, $state)?> $crate::SchemaWrite<C>
            for $target<$key, $value $(, $state)?>
        where
            $key: $crate::SchemaWrite<C, Src: Sized>,
            $value: $crate::SchemaWrite<C, Src: Sized>,
            $($($state: $state_constraint,)*)?
        {
            type Src = $target<$key::Src, $value::Src $(, $state)?>;

            #[inline]
            fn size_of(src: &Self::Src) -> $crate::WriteResult<usize> {
                <$name<$key, $value, C::LengthEncoding $(, $state)?, $crate::containers::AllowDuplicateKeys> as $crate::SchemaWrite<C>>::size_of(src)
            }

            #[inline]
            fn write(writer: impl $crate::io::Writer, src: &Self::Src) -> $crate::WriteResult<()> {
                <$name<$key, $value, C::LengthEncoding $(, $state)?, $crate::containers::AllowDuplicateKeys> as $crate::SchemaWrite<C>>::write(writer, src)
            }
        }

        $(#[cfg($cfg)])?
        unsafe impl<'de, C: $crate::config::Config, $key, $value $(, $state)?> $crate::SchemaRead<'de, C>
            for $target<$key, $value $(, $state)?>
        where
            $key: $crate::SchemaRead<'de, C>,
            $value: $crate::SchemaRead<'de, C>,
            $($key::Dst: $constraint,)*
            $($($state: $state_constraint,)*)?
        {
            type Dst = $target<$key::Dst, $value::Dst $(, $state)?>;

            #[inline]
            fn read(
                reader: impl $crate::io::Reader<'de>,
                dst: &mut core::mem::MaybeUninit<Self::Dst>,
            ) -> $crate::ReadResult<()> {
                <$name<$key, $value, C::LengthEncoding $(, $state)?, $crate::containers::AllowDuplicateKeys> as $crate::SchemaRead<'de, C>>::read(reader, dst)
            }
        }
    };
}

pub(crate) use map_container;

/// [`map_container!`] for set-like collections, which key on the element itself.
macro_rules! set_container {
    (
        $(#[cfg($cfg:meta)])?
        $(#[doc = $doc:expr])*

        $name:ident => $target:ident<$key:ident : $($constraint:path)|*
            $(, $state:ident : $($state_constraint:path)|* = $state_default:ty)?>,
        $with_capacity:expr
        $(, $cap_unique_keys:ident)?
    ) => {
        $crate::containers::map_container! {
            @struct $(#[cfg($cfg)])? $(#[doc = $doc])* $name<$key> $(, $state = $state_default)?
        }

        $(#[cfg($cfg)])?
        unsafe impl<C: $crate::config::ConfigCore, $key, Len, Dup $(, $state)?>
            $crate::SchemaWrite<C> for $name<$key, Len $(, $state)?, Dup>
        where
            Len: $crate::len::SeqLen<C>,
            $key: $crate::SchemaWrite<C, Src: Sized>,
            $($($state: $state_constraint,)*)?
        {
            type Src = $target<$key::Src $(, $state)?>;

            #[inline]
            fn size_of(src: &Self::Src) -> $crate::WriteResult<usize> {
                $crate::schema::size_of_elem_iter::<$key, Len, C>(src.iter())
            }

            #[inline]
            fn write(writer: impl $crate::io::Writer, src: &Self::Src) -> $crate::WriteResult<()> {
                $crate::schema::write_elem_iter_prealloc_check::<$key, Len, C>(writer, src.iter())
            }
        }

        $(#[cfg($cfg)])?
        unsafe impl<'de, C: $crate::config::ConfigCore, $key, Len, Dup $(, $state)?>
            $crate::SchemaRead<'de, C> for $name<$key, Len $(, $state)?, Dup>
        where
            Len: $crate::len::SeqLen<C>,
            Dup: $crate::containers::DuplicateKeyPolicy,
            $key: $crate::SchemaRead<'de, C>,
            $($key::Dst: $constraint,)*
            $($($state: $state_constraint,)*)?
        {
            type Dst = $target<$key::Dst $(, $state)?>;

            #[inline]
            fn read(
                reader: impl $crate::io::Reader<'de>,
                dst: &mut core::mem::MaybeUninit<Self::Dst>,
            ) -> $crate::ReadResult<()> {
                $crate::containers::read_elem_seq::<$key, Len, C, _>(
                    reader,
                    dst,
                    // Reserve capacity, capped for unique keys; iteration still uses
                    // the decoded length.
                    |len| $with_capacity(
                        $crate::containers::seq_capacity!($key::Dst, len $(, $cap_unique_keys)?)
                        $(, <$state as Default>::default())?
                    ),
                    // `insert` reports whether the value is new, so negate it.
                    |set, k| Dup::check(!set.insert(k)),
                )
            }
        }

        $(#[cfg($cfg)])?
        unsafe impl<C: $crate::config::Config, $key $(, $state)?> $crate::SchemaWrite<C>
            for $target<$key $(, $state)?>
        where
            $key: $crate::SchemaWrite<C, Src: Sized>,
            $($($state: $state_constraint,)*)?
        {
            type Src = $target<$key::Src $(, $state)?>;

            #[inline]
            fn size_of(src: &Self::Src) -> $crate::WriteResult<usize> {
                <$name<$key, C::LengthEncoding $(, $state)?, $crate::containers::AllowDuplicateKeys> as $crate::SchemaWrite<C>>::size_of(src)
            }

            #[inline]
            fn write(writer: impl $crate::io::Writer, src: &Self::Src) -> $crate::WriteResult<()> {
                <$name<$key, C::LengthEncoding $(, $state)?, $crate::containers::AllowDuplicateKeys> as $crate::SchemaWrite<C>>::write(writer, src)
            }
        }

        $(#[cfg($cfg)])?
        unsafe impl<'de, C: $crate::config::Config, $key $(, $state)?> $crate::SchemaRead<'de, C>
            for $target<$key $(, $state)?>
        where
            $key: $crate::SchemaRead<'de, C>,
            $($key::Dst: $constraint,)*
            $($($state: $state_constraint,)*)?
        {
            type Dst = $target<$key::Dst $(, $state)?>;

            #[inline]
            fn read(
                reader: impl $crate::io::Reader<'de>,
                dst: &mut core::mem::MaybeUninit<Self::Dst>,
            ) -> $crate::ReadResult<()> {
                <$name<$key, C::LengthEncoding $(, $state)?, $crate::containers::AllowDuplicateKeys> as $crate::SchemaRead<'de, C>>::read(reader, dst)
            }
        }
    };
}

#[cfg(feature = "indexmap")]
pub(crate) use set_container;

map_container! {
    #[cfg(feature = "std")]
    /// A [`HashMap`](std::collections::HashMap) with a customizable length encoding and
    /// [`DuplicateKeyPolicy`].
    ///
    /// # Examples
    ///
    /// Reject an encoded map that repeats a key, rather than letting the last
    /// entry win:
    ///
    /// ```
    /// # #[cfg(all(feature = "std", feature = "derive"))] {
    /// # use std::collections::{HashMap, hash_map::RandomState};
    /// # use wincode::{ReadError, containers, len::BincodeLen};
    /// # use wincode_derive::{SchemaWrite, SchemaRead};
    /// #[derive(SchemaWrite, SchemaRead, PartialEq, Debug)]
    /// struct MyStruct {
    ///     #[wincode(with = "containers::HashMap<u32, u64, BincodeLen, RandomState, containers::CheckUniqueKeys>")]
    ///     map: HashMap<u32, u64>,
    /// }
    ///
    /// let my_struct = MyStruct { map: HashMap::from([(1, 10), (2, 20)]) };
    /// let bytes = wincode::serialize(&my_struct).unwrap();
    /// assert_eq!(my_struct, wincode::deserialize(&bytes).unwrap());
    ///
    /// // The same two entries, but keyed on `1` twice.
    /// let dupes = wincode::serialize(&vec![(1u32, 10u64), (1, 20)]).unwrap();
    /// assert!(matches!(
    ///     wincode::deserialize::<MyStruct>(&dupes),
    ///     Err(ReadError::Custom(_)),
    /// ));
    /// # }
    /// ```
    HashMap => StdHashMap<K: Hash | Eq, V, S: BuildHasher | Default = StdRandomState>,
    StdHashMap::with_capacity_and_hasher,
    cap_unique_keys
}

map_container! {
    #[cfg(feature = "alloc")]
    /// Like `HashMap`, for [`BTreeMap`](alloc::collections::BTreeMap).
    BTreeMap => AllocBTreeMap<K: Ord, V>,
    |_| AllocBTreeMap::new()
}

set_container! {
    #[cfg(feature = "std")]
    /// Like [`HashMap`], for [`HashSet`](std::collections::HashSet). A set keys on the
    /// element itself, so [`CheckUniqueKeys`] rejects a repeated value.
    HashSet => StdHashSet<K: Hash | Eq, S: BuildHasher | Default = StdRandomState>,
    StdHashSet::with_capacity_and_hasher,
    cap_unique_keys
}

set_container! {
    #[cfg(feature = "alloc")]
    /// Like `HashSet`, for [`BTreeSet`](alloc::collections::BTreeSet).
    BTreeSet => AllocBTreeSet<K: Ord>,
    |_| AllocBTreeSet::new()
}

#[cfg(feature = "indexmap")]
pub use super::external::indexmap::{IndexMap, IndexSet};

/// Newtype that collects a fallible iterator into `Result<C, E>` while preserving `size_hint`.
///
/// Unlike `collect::<Result<V, E>>()`, which loses the size hint on error, this type
/// drives `V::from_iter` through an adaptor that stops on the first error but keeps
/// `size_hint` accurate so that `V` can preallocate its full expected capacity.
struct ResultPrealloc<T, E>(Result<T, E>);

impl<A, E, V: FromIterator<A>> FromIterator<Result<A, E>> for ResultPrealloc<V, E> {
    fn from_iter<I: IntoIterator<Item = Result<A, E>>>(iter: I) -> ResultPrealloc<V, E> {
        struct Iter<I, E> {
            inner: I,
            error: Option<E>,
        }

        impl<I: Iterator<Item = Result<T, E>>, T, E> Iterator for Iter<I, E> {
            type Item = T;

            #[inline]
            fn next(&mut self) -> Option<Self::Item> {
                self.inner.next()?.map_err(|e| self.error = Some(e)).ok()
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>) {
                self.inner.size_hint()
            }
        }

        let mut iter = Iter {
            inner: iter.into_iter(),
            error: None,
        };
        let result = V::from_iter(&mut iter);
        ResultPrealloc(iter.error.map_or(Ok(result), Err))
    }
}

/// Extension trait that adds [`collect_result_prealloc`](CollectResultExt::collect_result_prealloc)
/// to any fallible iterator, collecting into `Result<B, E>` with preallocation-friendly size hints.
trait CollectResultExt<T, E>: Iterator<Item = Result<T, E>> {
    #[inline]
    fn collect_result_prealloc<B: FromIterator<T>>(self) -> Result<B, E>
    where
        Self: Sized,
    {
        self.collect::<ResultPrealloc<B, E>>().0
    }
}
impl<T, E, I> CollectResultExt<T, E> for I where I: Iterator<Item = Result<T, E>> {}

/// A generic sequence schema for custom collections that implement
/// [`FromIterator`] (for reading) and whose references implement
/// [`IntoIterator`] with an [`ExactSizeIterator`] (for writing).
///
/// Works for both element sequences and key-value maps:
/// - For element collections (sets, ordered sets, etc.) whose reference
///   iterators yield `&T`, the schema for `T` is used directly.
/// - For map-like collections whose reference iterators yield `(&K, &V)` pairs,
///   the pair itself acts as the schema (automatically satisfied when `K` and
///   `V` implement `SchemaWrite<C>`).
///
/// Intended for external collection types that cannot have a dedicated
/// schema impl added directly. Unlike [`Vec`], [`VecDeque`], and [`BinaryHeap`], this
/// container relies on the collection's [`FromIterator`] impl rather than
/// writing directly into preallocated memory.
///
/// For manual [`SchemaWrite`] implementations that emit a sequence from an
/// ad-hoc iterator rather than a concrete collection, see
/// [`encode_from_iter_prealloc_check`] (and its check-skipping counterpart
/// [`encode_from_iter`]).
///
/// # Allocation efficiency
///
/// During deserialization, the iterator passed to [`FromIterator`] has a
/// precise [`size_hint`](Iterator::size_hint) matching the number of elements
/// produced, unless a read error is encountered. Collections whose
/// [`FromIterator`] implementation uses the size hint to preallocate capacity
/// will allocate optimally. Collections that do not use it will not benefit.
///
/// # Examples
///
/// ```ignore
/// use some_crate::{IndexSet, MyMap};
/// use wincode::{SchemaRead, SchemaWrite, containers::FromIntoIterator, len::BincodeLen};
///
/// #[derive(SchemaRead, SchemaWrite)]
/// struct MyData {
///     #[wincode(with = "FromIntoIterator<IndexSet<u32>, BincodeLen>")]
///     items: IndexSet<u32>,
///     #[wincode(with = "FromIntoIterator<MyMap<u32, u64>, BincodeLen>")]
///     map: MyMap<u32, u64>,
/// }
/// ```
pub struct FromIntoIterator<Coll, Len>(PhantomData<(Coll, Len)>);

unsafe impl<Coll, Len, C: ConfigCore> SchemaWrite<C> for FromIntoIterator<Coll, Len>
where
    Len: SeqLen<C>,
    Coll: IntoIterator,
    for<'a> &'a Coll: IntoIterator<Item: SchemaWrite<C>, IntoIter: ExactSizeIterator>,
    for<'a> <&'a Coll as IntoIterator>::Item:
        Borrow<<<&'a Coll as IntoIterator>::Item as SchemaWrite<C>>::Src>,
{
    type Src = Coll;

    #[inline]
    fn size_of(src: &Coll) -> WriteResult<usize> {
        size_of_elem_iter::<<&Coll as IntoIterator>::Item, Len, C>(src.into_iter())
    }

    #[inline]
    fn write(writer: impl Writer, src: &Coll) -> WriteResult<()> {
        let iter = src.into_iter();
        Len::prealloc_check::<Coll::Item>(iter.len())?;
        write_elem_iter::<<&Coll as IntoIterator>::Item, Len, C>(writer, iter)
    }
}

unsafe impl<'de, Coll, Len, C: ConfigCore> SchemaRead<'de, C> for FromIntoIterator<Coll, Len>
where
    Len: SeqLen<C>,
    Coll: IntoIterator<Item: SchemaRead<'de, C>>,
    Coll: FromIterator<<Coll::Item as SchemaRead<'de, C>>::Dst>,
{
    type Dst = Coll;

    #[inline]
    fn read(mut reader: impl Reader<'de>, dst: &mut MaybeUninit<Coll>) -> ReadResult<()> {
        let len =
            Len::read_prealloc_check::<<Coll::Item as SchemaRead<'de, C>>::Dst>(reader.by_ref())?;

        let coll = if let TypeMeta::Static { size, .. } = Coll::Item::TYPE_META {
            // SAFETY: `Item::TYPE_META` specifies a static size, so `len` reads of `Item::Dst`
            // will consume `size * len` bytes, fully consuming the trusted window.
            let mut reader = unsafe { reader.as_trusted_for_seq(len, size) }?;
            (0..len)
                .map(|_| Coll::Item::get(reader.by_ref()))
                .collect_result_prealloc()?
        } else {
            (0..len)
                .map(|_| Coll::Item::get(reader.by_ref()))
                .collect_result_prealloc()?
        };
        dst.write(coll);
        Ok(())
    }
}

/// Decode `slice.len()` items of `T` into contiguous, uninitialized memory.
///
/// Errors if fewer than `slice.len()` items are available in the [`Reader`]
/// or any item fails to decode.
///
/// On success, every slot in `slice` is initialized.
/// On error or panic, any elements that were initialized before failure are
/// dropped, and the remaining slots stay uninitialized.
///
/// # Examples
///
/// ```
/// # #[cfg(feature = "alloc")] {
/// # use wincode::containers::decode_into_slice_t;
/// # use wincode::config::DefaultConfig;
/// # type C = DefaultConfig;
/// let data = [1u64, 2, 3, 4, 5, 6];
/// let serialized = wincode::serialize(&data).unwrap();
///
/// let mut dst: Vec<u64> = Vec::with_capacity(6);
///
/// decode_into_slice_t::<u64, C>(
///     &serialized[..],
///     &mut dst.spare_capacity_mut()[..6],
/// )
/// .unwrap();
///
/// unsafe { dst.set_len(6) }
///
/// assert_eq!(dst, data);
/// # }
/// ```
///
/// ```
/// # #[cfg(feature = "alloc")] {
/// # use wincode::containers::decode_into_slice_t;
/// # use wincode::config::DefaultConfig;
/// # type C = DefaultConfig;
/// let data = [1u64, 2, 3, 4, 5, 6];
/// let serialized = wincode::serialize(&data).unwrap();
///
/// let mut dst: Vec<u64> = Vec::with_capacity(7);
///
/// let result = decode_into_slice_t::<u64, C>(
///     &serialized[..],
///     &mut dst.spare_capacity_mut()[..7],
/// );
///
/// // Only 6 elements were serialized.
/// assert!(result.is_err());
/// # }
/// ```
#[inline]
pub fn decode_into_slice_t<'de, T, C>(
    mut reader: impl Reader<'de>,
    slice: &mut [MaybeUninit<T::Dst>],
) -> ReadResult<()>
where
    T: SchemaRead<'de, C>,
    C: ConfigCore,
{
    let base = slice.as_mut_ptr();
    let len = slice.len();
    let mut guard = SliceDropGuard::<T::Dst>::new(base);

    match T::TYPE_META {
        TypeMeta::Static {
            zero_copy: true, ..
        } => {
            // SAFETY: `zero_copy: true` guarantees `T::Dst` is zero-copy eligible
            // (no invalid bit patterns, no layout requirements, no endianness checks, etc.).
            unsafe { reader.copy_into_slice_t(slice) }?
        }
        TypeMeta::Static {
            size,
            zero_copy: false,
        } => {
            // SAFETY: `T::TYPE_META` specifies a static size, so `len` reads of `T::Dst`
            // will consume `size * len` bytes, fully consuming the trusted window.
            let mut reader = unsafe { reader.as_trusted_for_seq(len, size) }?;
            for i in 0..len {
                // SAFETY: `i < len` and `base` is valid for `len` elements.
                let slot = unsafe { &mut *base.add(i) };
                T::read(reader.by_ref(), slot)?;
                guard.inc_len();
            }
        }
        TypeMeta::Dynamic => {
            for i in 0..len {
                // SAFETY: `i < len` and `base` is valid for `len` elements.
                let slot = unsafe { &mut *base.add(i) };
                T::read(reader.by_ref(), slot)?;
                guard.inc_len();
            }
        }
    }

    mem::forget(guard);
    Ok(())
}

/// Allocate a container and decode `len` items into its uninitialized storage.
///
/// For statically sized encodings, requests a trusted byte window before calling
/// `make`. Readers that validate this window reject truncated input before allocation;
/// other readers retain their normal checks during decoding. Dynamic encodings
/// cannot be checked upfront.
///
/// `get_slice` must return at least `len` slots. On success, the first `len` slots
/// are initialized. The caller must finalize the container, for example by setting
/// a vector's length or calling `assume_init()` on a boxed or reference-counted
/// slice whose allocation contains exactly `len` slots.
/// On decode failure, initialized elements are dropped as in [`decode_into_slice_t`].
///
/// # Panics
///
/// Panics if `get_slice` returns a slice whose length is less than `len`.
#[inline]
pub fn decode_into_container_t<'de, T, C, A>(
    mut reader: impl Reader<'de>,
    len: usize,
    make: impl FnOnce(usize) -> A,
    get_slice: impl FnOnce(&mut A) -> &mut [MaybeUninit<T::Dst>],
) -> ReadResult<A>
where
    T: SchemaRead<'de, C>,
    C: ConfigCore,
{
    macro_rules! decode {
        ($reader:expr) => {{
            let mut container = make(len);
            let slice = &mut get_slice(&mut container)[..len];
            decode_into_slice_t::<T, C>($reader, slice)?;
            container
        }};
    }

    Ok(match T::TYPE_META {
        TypeMeta::Static { size, .. } => {
            // SAFETY: `T::TYPE_META` specifies a static size, so `len` reads of `T::Dst`
            // will consume `size * len` bytes, fully consuming the trusted window.
            let reader = unsafe { reader.as_trusted_for_seq(len, size) }?;
            decode!(reader)
        }
        TypeMeta::Dynamic => decode!(reader),
    })
}

/// Encode a sequence of `T` from an iterator into the [`Writer`].
///
/// Writes the sequence length (encoded per `Len`) followed by each item
/// yielded by `src`. This is the encoding counterpart of the full sequence
/// read performed by container types such as [`Vec`]: the produced wire format
/// is identical to serializing a `Vec<T::Src>` (or any other sequence) with the
/// same element type `T`, length encoding `Len`, and configuration `C`.
///
/// `src` is any [`IntoIterator`] whose iterator is an [`ExactSizeIterator`], so
/// a sequence can be encoded directly from a lazily-produced iterator (a range,
/// a `map`/`filter` chain, borrowed views into several sources, …) without
/// first materializing it into a collection.
///
/// # Comparison with [`FromIntoIterator`]
///
/// [`FromIntoIterator`] is a [`with`](crate)-adapter: it plugs an existing
/// collection type that exposes the standard [`IntoIterator`]/[`FromIterator`]
/// trait shape into a derived [`SchemaWrite`]/[`SchemaRead`] impl. Reach for it
/// when you have a concrete container to (de)serialize through a field
/// attribute.
///
/// `encode_from_iter_prealloc_check` is the lower-level building block for
/// *manual* [`SchemaWrite`] implementations: it lets you emit a sequence from an
/// ad-hoc iterator without needing a collection that implements those traits.
///
/// # Preallocation check
///
/// Before encoding, this validates the length against the configured
/// preallocation limit (see [`SeqLen::prealloc_check`]) and returns an error if
/// it would be exceeded. This mirrors [`SeqLen::read_prealloc_check`], which is
/// applied on deserialization, so a wire format produced here is guaranteed to
/// be accepted on read-back under the *same* configuration `C` and length
/// encoding `Len`. This is the recommended entry point; use
/// [`encode_from_iter`] only when the check is undesirable or has already been
/// performed.
///
/// # Examples
///
/// ```
/// # #[cfg(feature = "alloc")] {
/// use wincode::config::{Config, DefaultConfig};
/// use wincode::containers::encode_from_iter_prealloc_check;
/// use wincode::io::Writer;
///
/// type C = DefaultConfig;
/// type Len = <C as Config>::LengthEncoding;
///
/// // Encode 0², 1², … 5² straight from a lazy iterator — the sequence is
/// // never materialized into an intermediate `Vec`.
/// let mut buf = Vec::new();
/// encode_from_iter_prealloc_check::<u32, Len, C>(buf.by_ref(), (0u32..6).map(|i| i * i))
///     .unwrap();
///
/// assert_eq!(wincode::deserialize::<Vec<u32>>(&buf).unwrap(), [0, 1, 4, 9, 16, 25]);
/// # }
/// ```
#[cfg(feature = "alloc")]
#[inline]
pub fn encode_from_iter_prealloc_check<T, Len, C>(
    writer: impl Writer,
    src: impl IntoIterator<IntoIter: ExactSizeIterator, Item: Borrow<T::Src>>,
) -> WriteResult<()>
where
    C: ConfigCore,
    Len: SeqLen<C>,
    T: SchemaWrite<C>,
    T::Src: Sized,
{
    write_elem_iter_prealloc_check::<T, Len, C>(writer, src.into_iter())
}

/// Like [`encode_from_iter_prealloc_check`], but **skips** the preallocation
/// size check.
///
/// Use this only when the check is undesirable, or when you have already
/// validated the length yourself via [`SeqLen::prealloc_check`]. Because no
/// check is performed here, the produced length may exceed the configured
/// preallocation limit and be rejected on deserialization by
/// [`SeqLen::read_prealloc_check`]; prefer [`encode_from_iter_prealloc_check`]
/// unless you specifically need to bypass the check.
///
/// See [`encode_from_iter_prealloc_check`] for details on the wire format and
/// how this relates to [`FromIntoIterator`].
///
/// # Examples
///
/// ```
/// # #[cfg(feature = "alloc")] {
/// use wincode::config::{Config, DefaultConfig};
/// use wincode::containers::encode_from_iter;
/// use wincode::io::Writer;
/// use wincode::len::SeqLen;
///
/// type C = DefaultConfig;
/// type Len = <C as Config>::LengthEncoding;
///
/// let squares = (0u32..6).map(|i| i * i);
///
/// // The caller is responsible for the preallocation check when using this
/// // variant, so the same configuration accepts the result on deserialization.
/// assert!(<Len as SeqLen<C>>::prealloc_check::<u32>(squares.len()).is_ok());
///
/// let mut buf = Vec::new();
/// encode_from_iter::<u32, Len, C>(buf.by_ref(), squares).unwrap();
///
/// assert_eq!(wincode::deserialize::<Vec<u32>>(&buf).unwrap(), [0, 1, 4, 9, 16, 25]);
/// # }
/// ```
#[inline]
pub fn encode_from_iter<T, Len, C>(
    writer: impl Writer,
    src: impl IntoIterator<IntoIter: ExactSizeIterator, Item: Borrow<T::Src>>,
) -> WriteResult<()>
where
    C: ConfigCore,
    Len: SeqLen<C>,
    T: SchemaWrite<C>,
{
    write_elem_iter::<T, Len, C>(writer, src.into_iter())
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use {
        crate::{
            Deserialize, ReadError, SchemaWrite, Serialize, WriteError,
            config::DefaultConfig,
            containers::{self, CheckUniqueKeys, encode_from_iter},
            deserialize,
            len::{BincodeLen, UseIntLen},
            serialize,
        },
        core::iter::repeat_n,
        std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, hash_map::RandomState},
    };

    fn dup_key_map_bytes() -> Vec<u8> {
        serialize(&vec![(1u32, 10u64), (1, 20)]).unwrap()
    }

    fn dup_elem_set_bytes() -> Vec<u8> {
        serialize(&vec![7u32, 7]).unwrap()
    }

    #[test]
    fn allows_duplicates_by_default() {
        let bytes = dup_key_map_bytes();

        let plain: HashMap<u32, u64> = deserialize(&bytes).unwrap();
        let loose = <containers::HashMap<u32, u64, BincodeLen>>::deserialize(&bytes).unwrap();
        assert_eq!(loose, HashMap::from([(1, 20)]));
        assert_eq!(loose, plain);

        let bytes = dup_elem_set_bytes();
        let plain: HashSet<u32> = deserialize(&bytes).unwrap();
        let loose = <containers::HashSet<u32, BincodeLen>>::deserialize(&bytes).unwrap();
        assert_eq!(loose, HashSet::from([7]));
        assert_eq!(loose, plain);
    }

    #[test]
    fn strict_maps_reject_duplicate_keys() {
        let bytes = dup_key_map_bytes();

        assert!(matches!(
            <containers::HashMap<u32, u64, BincodeLen, RandomState, CheckUniqueKeys>>::deserialize(
                &bytes
            ),
            Err(ReadError::Custom(_)),
        ));
        assert!(matches!(
            <containers::BTreeMap<u32, u64, BincodeLen, CheckUniqueKeys>>::deserialize(&bytes),
            Err(ReadError::Custom(_)),
        ));
    }

    #[test]
    fn strict_sets_reject_duplicate_elements() {
        let bytes = dup_elem_set_bytes();

        assert!(matches!(
            <containers::HashSet<u32, BincodeLen, RandomState, CheckUniqueKeys>>::deserialize(
                &bytes
            ),
            Err(ReadError::Custom(_)),
        ));
        assert!(matches!(
            <containers::BTreeSet<u32, BincodeLen, CheckUniqueKeys>>::deserialize(&bytes),
            Err(ReadError::Custom(_)),
        ));
    }

    #[test]
    fn strict_decoding_accepts_unique_keys() {
        let map = BTreeMap::from([(1u32, 10u64), (2, 20), (3, 30)]);
        let bytes = serialize(&map).unwrap();
        let strict =
            <containers::BTreeMap<u32, u64, BincodeLen, CheckUniqueKeys>>::deserialize(&bytes)
                .unwrap();
        assert_eq!(strict, map);

        let set = BTreeSet::from([1u32, 2, 3]);
        let bytes = serialize(&set).unwrap();
        let strict =
            <containers::BTreeSet<u32, BincodeLen, CheckUniqueKeys>>::deserialize(&bytes).unwrap();
        assert_eq!(strict, set);
    }

    /// Statically sized elements read through a trusted window and dynamic ones do not,
    /// so the check has to hold on both paths.
    #[test]
    fn strict_decoding_covers_dynamically_sized_keys() {
        let bytes = serialize(&vec![("a".to_string(), 1u64), ("a".to_string(), 2)]).unwrap();
        assert!(matches!(
            <containers::BTreeMap<String, u64, BincodeLen, CheckUniqueKeys>>::deserialize(&bytes),
            Err(ReadError::Custom(_)),
        ));

        let bytes = serialize(&vec!["a".to_string(), "a".to_string()]).unwrap();
        assert!(matches!(
            <containers::BTreeSet<String, BincodeLen, CheckUniqueKeys>>::deserialize(&bytes),
            Err(ReadError::Custom(_)),
        ));
    }

    #[test]
    fn keyed_containers_encode_like_the_plain_schemas() {
        // `BTreeMap`/`BTreeSet` iterate deterministically, so the bytes are comparable.
        let map = BTreeMap::from([(1u32, 10u64), (2, 20)]);
        let container = <containers::BTreeMap<u32, u64, BincodeLen>>::serialize(&map).unwrap();
        assert_eq!(container, serialize(&map).unwrap());
        assert_eq!(container, bincode::serialize(&map).unwrap());

        let set = BTreeSet::from([1u32, 2]);
        let container = <containers::BTreeSet<u32, BincodeLen>>::serialize(&set).unwrap();
        assert_eq!(container, serialize(&set).unwrap());
        assert_eq!(container, bincode::serialize(&set).unwrap());
    }

    #[test]
    fn keyed_containers_customize_the_length_encoding() {
        type ShortMap = containers::BTreeMap<u32, u64, UseIntLen<u16>>;

        let map = BTreeMap::from([(1u32, 10u64), (2, 20)]);
        let bytes = ShortMap::serialize(&map).unwrap();
        assert_eq!(
            bytes.len(),
            size_of::<u16>() + map.len() * (size_of::<u32>() + size_of::<u64>()),
        );
        assert_eq!(ShortMap::deserialize(&bytes).unwrap(), map);

        // The `u16` prefix is not interchangeable with the default `u64` one.
        assert!(<containers::BTreeMap<u32, u64, BincodeLen>>::deserialize(&bytes).is_err());
    }

    #[test]
    fn encode_from_iter_rejects_trusted_window_overflow() {
        // Addition wrap: 8-byte BincodeLen prefix + 1 * (usize::MAX - 7) wraps to 0.
        let mut buf = [0u8; 16];
        let err = encode_from_iter::<u8, BincodeLen, DefaultConfig>(
            &mut buf[..],
            repeat_n(0xAAu8, usize::MAX - 7),
        )
        .unwrap_err();
        assert!(matches!(
            err,
            WriteError::LengthEncodingOverflow("usize::MAX")
        ));
        assert_eq!(buf, [0u8; 16]);

        // Addition wrap with u64 elements into Vec: 8 + 8 * (usize::MAX / 8) wraps to 0.
        let mut out = Vec::new();
        let err = encode_from_iter::<u64, BincodeLen, DefaultConfig>(
            &mut out,
            repeat_n(0x4141_4141_4141_4141u64, usize::MAX / size_of::<u64>()),
        )
        .unwrap_err();
        assert!(matches!(
            err,
            WriteError::LengthEncodingOverflow("usize::MAX")
        ));
        assert!(out.is_empty());

        // Multiplication overflow: 8 * (usize::MAX / 8 + 1) overflows usize.
        let mut out = Vec::new();
        let err = encode_from_iter::<u64, BincodeLen, DefaultConfig>(
            &mut out,
            repeat_n(0u64, (usize::MAX / size_of::<u64>()) + 1),
        )
        .unwrap_err();
        assert!(matches!(
            err,
            WriteError::LengthEncodingOverflow("usize::MAX")
        ));
        assert!(out.is_empty());
    }

    #[test]
    fn from_into_iterator_size_of_rejects_overflow() {
        struct HugeSeq(usize);

        impl IntoIterator for HugeSeq {
            type Item = u64;
            type IntoIter = core::iter::RepeatN<u64>;

            fn into_iter(self) -> Self::IntoIter {
                repeat_n(0u64, self.0)
            }
        }

        impl IntoIterator for &HugeSeq {
            type Item = u64;
            type IntoIter = core::iter::RepeatN<u64>;

            fn into_iter(self) -> Self::IntoIter {
                repeat_n(0u64, self.0)
            }
        }

        let err = <containers::FromIntoIterator<HugeSeq, BincodeLen> as SchemaWrite<
            DefaultConfig,
        >>::size_of(&HugeSeq(usize::MAX / size_of::<u64>()))
        .unwrap_err();
        assert!(matches!(
            err,
            WriteError::LengthEncodingOverflow("usize::MAX")
        ));
    }
}
