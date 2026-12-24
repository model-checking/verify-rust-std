// Type-checking environment for the isolated core module. Never linked or run.
#![no_core]
#![feature(
    no_core,
    staged_api,
    lang_items,
    rustc_attrs,
    auto_traits,
    unboxed_closures,
    intrinsics,
    decl_macro
)]
#![allow(internal_features, unused_variables, dead_code)]
#![rustc_coherence_is_core]
#![unstable(feature = "vf", issue = "none")]

#[lang = "pointee_sized"]
pub trait PointeeSized {}
#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}
#[lang = "sized"]
pub trait Sized: MetaSized {}
#[lang = "copy"]
pub trait Copy {}
#[lang = "freeze"]
pub unsafe auto trait Freeze {}
impl<T: ?Sized> Copy for &T {}
impl<T: ?Sized> Copy for *const T {}
impl<T: ?Sized> Copy for *mut T {}
impl Copy for usize {}
impl Copy for i32 {}
impl Copy for bool {}
impl<T: Copy, const N: usize> Copy for [T; N] {}
#[lang = "legacy_receiver"]
pub trait LegacyReceiver {}
impl<T: ?Sized> LegacyReceiver for &T {}
impl<T: ?Sized> LegacyReceiver for &mut T {}
#[lang = "unsize"]
pub trait Unsize<T: ?Sized> {}
#[lang = "coerce_unsized"]
pub trait CoerceUnsized<T> {}
impl<'a, T: ?Sized + Unsize<U>, U: ?Sized> CoerceUnsized<&'a U> for &'a T {}
impl<'a, T: ?Sized + Unsize<U>, U: ?Sized> CoerceUnsized<&'a mut U> for &'a mut T {}
impl<T: ?Sized + Unsize<U>, U: ?Sized> CoerceUnsized<*mut U> for *mut T {}
pub unsafe auto trait Send {}
#[lang = "sync"]
pub unsafe auto trait Sync {}
pub trait Clone: Sized {
    fn clone(&self) -> Self;
}
pub trait Default: Sized {
    fn default() -> Self;
}
pub trait AsRef<T: ?Sized> {
    fn as_ref(&self) -> &T;
}

#[rustc_builtin_macro]
pub macro concat($($t:tt)*) {}
#[rustc_builtin_macro]
pub macro stringify($($t:tt)*) {}
#[rustc_builtin_macro]
pub macro derive($($t:tt)*) {}
#[rustc_builtin_macro]
pub macro Debug($($t:tt)*) {}

#[lang = "tuple_trait"]
pub trait Tuple {}
#[lang = "fn_once"]
#[rustc_paren_sugar]
pub trait FnOnce<A: Tuple> {
    #[lang = "fn_once_output"]
    type Output;
    extern "rust-call" fn call_once(self, a: A) -> Self::Output;
}
#[lang = "fn_mut"]
#[rustc_paren_sugar]
pub trait FnMut<A: Tuple>: FnOnce<A> {
    extern "rust-call" fn call_mut(&mut self, a: A) -> Self::Output;
}
#[lang = "fn"]
#[rustc_paren_sugar]
pub trait Fn<A: Tuple>: FnMut<A> {
    extern "rust-call" fn call(&self, a: A) -> Self::Output;
}
#[lang = "eq"]
pub trait PartialEq<Rhs = Self> {
    fn eq(&self, other: &Rhs) -> bool;
    fn ne(&self, other: &Rhs) -> bool { loop {} }
}
#[lang = "partial_ord"]
pub trait PartialOrd<Rhs = Self>: PartialEq<Rhs> {
    fn lt(&self, other: &Rhs) -> bool { loop {} }
    fn gt(&self, other: &Rhs) -> bool { loop {} }
    fn le(&self, other: &Rhs) -> bool { loop {} }
    fn ge(&self, other: &Rhs) -> bool { loop {} }
}
impl PartialEq for usize {
    fn eq(&self, other: &Self) -> bool { *self == *other }
}
impl PartialOrd for usize {}
macro_rules! arithmetic {
    ($lang:literal, $op:ident, $fn:ident) => {
        #[lang = $lang]
        pub trait $op<Rhs = Self> {
            type Output;
            fn $fn(self, rhs: Rhs) -> Self::Output;
        }
        impl $op for usize {
            type Output = usize;
            fn $fn(self, rhs: usize) -> usize { loop {} }
        }
    };
}
arithmetic!("add", Add, add);
arithmetic!("sub", Sub, sub);
arithmetic!("mul", Mul, mul);
arithmetic!("div", Div, div);
arithmetic!("rem", Rem, rem);
#[lang = "not"]
pub trait Not {
    type Output;
    fn not(self) -> Self::Output;
}
impl Not for bool {
    type Output = bool;
    fn not(self) -> bool { loop {} }
}
#[lang = "add_assign"]
pub trait AddAssign<Rhs = Self> {
    fn add_assign(&mut self, rhs: Rhs);
}
#[lang = "sub_assign"]
pub trait SubAssign<Rhs = Self> {
    fn sub_assign(&mut self, rhs: Rhs);
}
impl AddAssign for usize {
    fn add_assign(&mut self, rhs: usize) { loop {} }
}
impl SubAssign for usize {
    fn sub_assign(&mut self, rhs: usize) { loop {} }
}
#[lang = "Range"]
pub struct Range<I> {
    pub start: I,
    pub end: I,
}
#[lang = "RangeTo"]
pub struct RangeTo<I> {
    pub end: I,
}
#[lang = "RangeFrom"]
pub struct RangeFrom<I> {
    pub start: I,
}
#[lang = "index"]
pub trait Index<I> {
    type Output: ?Sized;
    fn index(&self, i: I) -> &Self::Output;
}
#[lang = "index_mut"]
pub trait IndexMut<I>: Index<I> {
    fn index_mut(&mut self, i: I) -> &mut Self::Output;
}
impl<T, I> Index<I> for [T] {
    type Output = [T];
    fn index(&self, i: I) -> &[T] { loop {} }
}
impl<T, I> IndexMut<I> for [T] {
    fn index_mut(&mut self, i: I) -> &mut [T] { loop {} }
}

// The native checker identifies Option::map by its canonical module path.
#[cfg(not(vf_proof))]
pub mod option {
    use super::FnOnce;
    #[lang = "Option"]
    pub enum Option<T> {
        #[lang = "None"]
        None,
        #[lang = "Some"]
        Some(T),
    }
    pub use Option::*;
    impl<T> Option<T> {
        pub fn map<U, F: FnOnce(T) -> U>(self, f: F) -> Option<U> { loop {} }
        pub fn map_or<U, F: FnOnce(T) -> U>(self, d: U, f: F) -> U { loop {} }
        pub fn unwrap_or(self, d: T) -> T { loop {} }
        pub fn is_some(&self) -> bool { loop {} }
    }
}
#[cfg(not(vf_proof))]
pub(crate) use option::Option;
#[cfg(vf_proof)]
#[lang = "Option"]
pub enum Option<T> {
    #[lang = "None"]
    None,
    #[lang = "Some"]
    Some(T),
}
#[cfg(vf_proof)]
pub use Option::*;
#[cfg(vf_proof)]
impl<T> Option<T> {
    pub fn map<U, F: FnOnce(T) -> U>(self, f: F) -> Option<U> { loop {} }
    pub fn unwrap_or(self, d: T) -> T { loop {} }
    pub fn is_some(&self) -> bool { loop {} }
}

pub enum Result<T, E> {
    Ok(T),
    Err(E),
}
#[cfg(vf_proof)]
// 26.10 cannot translate function operands. Only the Err constructor is
// passed to map_or in the checked methods.
pub struct ErrorConstructor {
    _tag: bool,
}
#[cfg(vf_proof)]
#[allow(non_upper_case_globals)]
pub const Err: ErrorConstructor = ErrorConstructor { _tag: true };
#[cfg(vf_proof)]
impl<T> Option<T> {
    pub fn map_or(self, d: Result<(), T>, _f: ErrorConstructor) -> Result<(), T> {
        match self {
            Some(x) => Result::Err(x),
            None => d,
        }
    }
}
pub use Result::*;

pub mod num {
    use super::*;
    pub struct NonZero<T>(T);
    impl Copy for NonZero<usize> {}
    impl NonZero<usize> {
        pub fn new(n: usize) -> Option<Self> { loop {} }
        pub fn get(self) -> usize { self.0 }
    }
}
pub mod intrinsics {
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "rust1", since = "1.0.0")]
    #[rustc_intrinsic]
    pub const fn size_of<T>() -> usize;
    pub unsafe fn unchecked_sub(a: usize, b: usize) -> usize { loop {} }
    pub unsafe fn transmute<T, U>(x: T) -> U { loop {} }
}
#[cfg(not(vf_proof))]
pub mod marker {
    use super::*;
    #[lang = "phantom_data"]
    pub struct PhantomData<T: ?Sized>;
    impl<T: ?Sized> Copy for PhantomData<T> {}
}
pub mod ptr {
    use super::*;
    use num::NonZero;
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "rust1", since = "1.0.0")]
    pub const fn without_provenance<T>(addr: usize) -> *const T { addr as *const T }
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "rust1", since = "1.0.0")]
    pub const fn without_provenance_mut<T>(addr: usize) -> *mut T { addr as *mut T }
    pub fn from_raw_parts<T>(p: *const T, n: usize) -> *const [T] { loop {} }
    pub fn from_raw_parts_mut<T>(p: *mut T, n: usize) -> *mut [T] { loop {} }
    #[repr(transparent)]
    pub struct NonNull<T: ?Sized> {
        pointer: *const T,
    }
    impl<T: ?Sized> Copy for NonNull<T> {}
    impl<T> PartialEq for NonNull<T> {
        fn eq(&self, other: &Self) -> bool { loop {} }
    }
    impl<T> NonNull<T> {
        #[stable(feature = "rust1", since = "1.0.0")]
        #[rustc_const_stable(feature = "rust1", since = "1.0.0")]
        pub const fn from_ref(r: &[T]) -> NonNull<[T]> { NonNull { pointer: r } }
        #[stable(feature = "rust1", since = "1.0.0")]
        #[rustc_const_stable(feature = "rust1", since = "1.0.0")]
        pub const fn from_mut(r: &mut [T]) -> NonNull<[T]> { NonNull { pointer: r } }
    }
    impl<T: ?Sized> NonNull<T> {
        #[stable(feature = "rust1", since = "1.0.0")]
        #[rustc_const_stable(feature = "rust1", since = "1.0.0")]
        pub const fn cast<U>(self) -> NonNull<U> { NonNull { pointer: self.pointer as *const U } }
        #[stable(feature = "rust1", since = "1.0.0")]
        #[rustc_const_stable(feature = "rust1", since = "1.0.0")]
        pub const fn as_ptr(self) -> *mut T { self.pointer as *mut T }
        pub unsafe fn as_ref<'a>(&self) -> &'a T { unsafe { &*self.pointer } }
        pub unsafe fn as_mut<'a>(&mut self) -> &'a mut T { unsafe { &mut *self.as_ptr() } }
    }
    impl<T> NonNull<T> {
        pub fn addr(self) -> NonZero<usize> { loop {} }
        pub fn is_aligned(self) -> bool { loop {} }
        pub unsafe fn add(self, n: usize) -> Self { loop {} }
        pub unsafe fn sub(self, n: usize) -> Self { loop {} }
        pub unsafe fn offset_from_unsigned(self, origin: Self) -> usize { loop {} }
        pub fn cast_array<const N: usize>(self) -> NonNull<[T; N]> { loop {} }
    }
}
#[cfg(not(vf_proof))]
impl<T> *mut T {
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "rust1", since = "1.0.0")]
    pub const unsafe fn add(self, n: usize) -> Self { loop {} }
    pub fn addr(self) -> usize { self as usize }
    pub fn cast<U>(self) -> *mut U { self as *mut U }
}
#[cfg(not(vf_proof))]
impl<T> *const T {
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "rust1", since = "1.0.0")]
    pub const unsafe fn add(self, n: usize) -> Self { loop {} }
    pub fn addr(self) -> usize { self as usize }
    pub fn cast_array<const N: usize>(self) -> *const [T; N] { loop {} }
}
#[cfg(not(vf_proof))]
impl<T> *mut [T] {
    pub fn as_mut_ptr(self) -> *mut T { self as *mut T }
    pub fn len(self) -> usize { loop {} }
    pub fn is_empty(self) -> bool { loop {} }
    pub unsafe fn split_at_mut(self, mid: usize) -> (Self, Self) { loop {} }
    pub unsafe fn split_at_mut_unchecked(self, mid: usize) -> (Self, Self) { loop {} }
    pub unsafe fn get_unchecked_mut<I>(self, i: I) -> Self { loop {} }
}

// Extension traits give raw and slice operations names that rsspec can resolve.
#[cfg(vf_proof)]
pub trait Address<T>: Sized {
    unsafe fn add(self, n: usize) -> Self;
    fn addr(self) -> usize;
}
#[cfg(vf_proof)]
impl<T> Address<T> for *mut T {
    unsafe fn add(self, n: usize) -> Self { loop {} }
    fn addr(self) -> usize { self as usize }
}
#[cfg(vf_proof)]
impl<T> Address<T> for *const T {
    unsafe fn add(self, n: usize) -> Self { loop {} }
    fn addr(self) -> usize { self as usize }
}
#[cfg(vf_proof)]
pub trait Raw<T>: Sized {
    fn as_mut_ptr(self) -> *mut T;
    fn len(self) -> usize;
    fn is_empty(self) -> bool;
    unsafe fn split_at_mut(self, mid: usize) -> (Self, Self);
    unsafe fn split_at_mut_unchecked(self, mid: usize) -> (Self, Self);
    unsafe fn get_unchecked_mut(self, i: Range<usize>) -> Self;
}
#[cfg(vf_proof)]
impl<T> Raw<T> for *mut [T] {
    fn as_mut_ptr(self) -> *mut T { self as *mut T }
    fn len(self) -> usize { loop {} }
    fn is_empty(self) -> bool { loop {} }
    unsafe fn split_at_mut(self, mid: usize) -> (Self, Self) { loop {} }
    unsafe fn split_at_mut_unchecked(self, mid: usize) -> (Self, Self) { loop {} }
    unsafe fn get_unchecked_mut(self, i: Range<usize>) -> Self { loop {} }
}
impl<T> [T] {
    #[cfg(not(vf_proof))]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "rust1", since = "1.0.0")]
    pub const fn len(&self) -> usize { loop {} }
    #[cfg(not(vf_proof))]
    pub fn split_at_mut_checked(&mut self, n: usize) -> Option<(&mut [T], &mut [T])> { loop {} }
    #[cfg(not(vf_proof))]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "rust1", since = "1.0.0")]
    pub const unsafe fn split_at_mut_unchecked(&mut self, n: usize) -> (&mut [T], &mut [T]) {
        loop {}
    }

    pub fn is_empty(&self) -> bool { loop {} }
    pub fn as_ptr(&self) -> *const T { self as *const [T] as *const T }
    pub fn is_sorted_by<'a, F: FnMut(&'a T, &'a T) -> bool>(&'a self, f: F) -> bool { loop {} }
    pub fn get<I>(&self, i: I) -> Option<&[T]> { loop {} }
    pub unsafe fn get_unchecked<I>(&self, i: I) -> &[T] { loop {} }
    pub fn first_chunk<const N: usize>(&self) -> Option<&[T; N]> { loop {} }
    pub fn last_chunk<const N: usize>(&self) -> Option<&[T; N]> { loop {} }
    pub fn split_first(&self) -> Option<(&T, &[T])> { loop {} }
    pub fn split_at(&self, n: usize) -> (&[T], &[T]) { loop {} }
    pub fn split_at_checked(&self, n: usize) -> Option<(&[T], &[T])> { loop {} }
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "rust1", since = "1.0.0")]
    pub const unsafe fn split_at_unchecked(&self, n: usize) -> (&[T], &[T]) { loop {} }
    pub fn split_at_mut(&mut self, n: usize) -> (&mut [T], &mut [T]) { loop {} }
}
impl<T, const N: usize> [T; N] {
    pub fn each_ref(&self) -> [&T; N] { loop {} }
    pub fn each_mut(&mut self) -> [&mut T; N] { loop {} }
}
impl usize {
    pub fn from(x: bool) -> usize { x as usize }
    pub fn min(self, b: usize) -> usize { loop {} }
    pub fn abs_diff(self, b: usize) -> usize { loop {} }
    pub fn checked_mul(self, b: usize) -> Option<usize> { loop {} }
    pub fn checked_add(self, b: usize) -> Option<usize> { loop {} }
    pub fn checked_sub(self, b: usize) -> Option<usize> { loop {} }
    pub fn saturating_sub(self, b: usize) -> usize { loop {} }
    pub fn div_ceil(self, b: usize) -> usize { loop {} }
    pub unsafe fn unchecked_sub(self, b: usize) -> usize { loop {} }
    pub unsafe fn unchecked_add(self, b: usize) -> usize { loop {} }
}
pub mod cmp {
    pub fn min(a: usize, b: usize) -> usize { loop {} }
    pub fn max(a: usize, b: usize) -> usize { loop {} }
}
pub mod ub_checks {
    pub trait Invariant {
        fn is_safe(&self) -> bool;
    }
    pub fn same_allocation<T>(p: *const T, q: *const T) -> bool { loop {} }
    pub fn can_dereference<T>(p: *const [T]) -> bool { loop {} }
    pub fn can_write<T>(p: *mut [T]) -> bool { loop {} }
}
pub mod hint {
    pub unsafe fn assert_unchecked(b: bool) { loop {} }
}
pub mod slice {
    pub unsafe fn from_raw_parts<'a, T>(data: *const T, len: usize) -> &'a [T] { loop {} }
    pub unsafe fn from_raw_parts_mut<'a, T>(data: *mut T, len: usize) -> &'a mut [T] { loop {} }
}
pub mod fmt {
    pub type Result = ();
    pub trait Debug {
        fn fmt(&self, f: &mut Formatter<'_>) -> Result;
    }
    pub struct Formatter<'a>(&'a ());
    pub struct DebugTuple;
    pub struct DebugStruct;
    impl Formatter<'_> {
        pub fn debug_tuple(&mut self, name: &str) -> DebugTuple { loop {} }
        pub fn debug_struct(&mut self, name: &str) -> DebugStruct { loop {} }
    }
    impl DebugTuple {
        pub fn field<T>(&mut self, x: &T) -> &mut Self { loop {} }
        pub fn finish(&mut self) -> Result { loop {} }
    }
    impl DebugStruct {
        pub fn field<T>(&mut self, name: &str, x: &T) -> &mut Self { loop {} }
        pub fn finish(&mut self) -> Result { loop {} }
    }
}
#[lang = "destruct"]
pub trait Destruct {}
impl fmt::Formatter<'_> {
    pub fn debug_struct_field1_finish<A>(&mut self, n: &str, a: &str, x: A) {}
    pub fn debug_struct_field2_finish<A, B>(&mut self, n: &str, a: &str, x: A, b: &str, y: B) {}
    pub fn debug_struct_field3_finish<A, B, C>(
        &mut self,
        n: &str,
        a: &str,
        x: A,
        b: &str,
        y: B,
        c: &str,
        z: C,
    ) {
    }
    pub fn debug_struct_field4_finish<A, B, C, D>(
        &mut self,
        n: &str,
        a: &str,
        x: A,
        b: &str,
        y: B,
        c: &str,
        z: C,
        d: &str,
        w: D,
    ) {
    }
}
#[cfg(vf_proof)]
pub trait Recast<T> {
    fn cast<U>(self) -> *mut U;
}
#[cfg(vf_proof)]
impl<T> Recast<T> for *mut T {
    fn cast<U>(self) -> *mut U { self as *mut U }
}
#[cfg(vf_proof)]
pub trait Slice<T> {
    fn len(&self) -> usize;
    unsafe fn split_at_mut_unchecked(&mut self, mid: usize) -> (&mut [T], &mut [T]);
    fn split_at_mut_checked(&mut self, mid: usize) -> Option<(&mut [T], &mut [T])>;
}
#[cfg(vf_proof)]
impl<T> Slice<T> for [T] {
    fn len(&self) -> usize { loop {} }
    unsafe fn split_at_mut_unchecked(&mut self, mid: usize) -> (&mut [T], &mut [T]) { loop {} }
    fn split_at_mut_checked(&mut self, mid: usize) -> Option<(&mut [T], &mut [T])> { loop {} }
}
#[cfg(vf_proof)]
pub mod mem {
    pub fn replace<T>(p: &mut T, value: T) -> T { loop {} }
}
#[cfg(vf_proof)]
pub fn empty<'a, T>() -> &'a mut [T] { &mut [] }
