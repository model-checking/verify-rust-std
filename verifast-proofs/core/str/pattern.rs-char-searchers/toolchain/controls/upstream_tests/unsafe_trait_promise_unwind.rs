// Run WITHOUT -ignore_unwind_paths. A promise of an unsafe trait's fn (G152) can be about unwinding too.

/*@
type_pred_decl <Self>.unwound : pred();
@*/

pub struct S { x: u8 }
pub struct Z { x: u8 }

/*@
pred s_unwound() = true;
pred z_unwound() = false;
type_pred_def <S>.unwound = s_unwound;
type_pred_def <Z>.unwound = z_unwound;
@*/

pub unsafe trait Good {
    fn f() -> usize;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result < 10;
    //@ on_unwind_ens thread_token(currentThread) &*& [_](<Self>.unwound)();
}

// Does not unwind.
unsafe impl Good for Z {
    fn f() -> usize
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result == 3;
    //@ on_unwind_ens false;
    { 3 }
}

// The same on a safe trait.
pub trait SafeTrait {
    fn f() -> usize;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread);
    //@ on_unwind_ens thread_token(currentThread) &*& [_](<Self>.unwound)(); //~should_fail
}

// An impl that does not keep the unwinding promise.
pub unsafe trait Broken {
    fn f() -> usize;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread);
    //@ on_unwind_ens false; //~should_fail
}

unsafe impl Broken for S {
    fn f() -> usize
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread);
    //@ on_unwind_ens thread_token(currentThread);
    { 3 }
}

fn main() {}
