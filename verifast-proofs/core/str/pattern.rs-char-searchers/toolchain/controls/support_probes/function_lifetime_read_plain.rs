unsafe fn read<'b>(p:&mut &'b u8) -> u8
    //@ req thread_token(currentThread) &*& *p |-> ?v0 &*& <&'b u8>.own(currentThread,v0);
    //@ ens thread_token(currentThread) &*& *p |-> v0 &*& <&'b u8>.own(currentThread,v0) &*& u8_own(currentThread,result);
    //@ on_unwind_ens false;
    {
        //@ open Shared_ref_own::<'b,u8>()(currentThread,v0);
        //@ open u8_share('b,currentThread,v0);
        //@ frac_borrow_mono('b,func_lft,u8_full_borrow_content(currentThread,v0));
        //@ open_frac_borrow(func_lft,u8_full_borrow_content(currentThread,v0),1);
        //@ open [?f]u8_full_borrow_content(currentThread,v0)();
        let result=**p;
        //@ close [f]u8_full_borrow_content(currentThread,v0)();
        //@ close_frac_borrow(f,u8_full_borrow_content(currentThread,v0));
        //@ close u8_share('b,currentThread,v0);
        //@ leak u8_share('b,currentThread,v0);
        //@ close Shared_ref_own::<'b,u8>()(currentThread,v0);
        //@ close u8_own(currentThread,result);
        result
    }
fn main() {}
