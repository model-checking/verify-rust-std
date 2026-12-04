
// The compiler supplies both projection equalities via these actual Rust bounds.
// The witness is a client of the production module and receives no storage rights.
pub(crate) unsafe fn ch7_pointer_shape<P: ?Sized + crate::ptr::Pointee<Metadata = M>, S: bounds::BuiltinDeref<Pointee = P>, M>(_slot: *mut S)
//@ req true;
//@ ens typeid(<S as intrinsics::bounds::BuiltinDeref>::Pointee) == typeid(P) &*& typeid(<P as ptr::metadata::Pointee>::Metadata) == typeid(M);
//@ on_unwind_ens false;
{}
