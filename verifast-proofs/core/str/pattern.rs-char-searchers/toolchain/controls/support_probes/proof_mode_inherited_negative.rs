unsafe trait Read {
    fn read(&mut self) -> u8;
    //@ req thread_token(currentThread) &*& *self |-> ?v0 &*& <Self>.own(currentThread,v0);
    //@ ens thread_token(currentThread) &*& *self |-> ?v1 &*& <Self>.own(currentThread,v1) &*& u8_own(currentThread,result);
    //@ on_unwind_ens thread_token(currentThread) &*& *self |-> ?v1 &*& <Self>.own(currentThread,v1);
}
unsafe impl<'b> Read for &'b u8 {
    fn read(&mut self) -> u8
    //@ req thread_token(currentThread) &*& *self |-> ?v0 &*& <Self>.own(currentThread,v0);
    //@ ens thread_token(currentThread) &*& *self |-> v0 &*& <Self>.own(currentThread,v0) &*& u8_own(currentThread,result);
    //@ on_unwind_ens false;
    /*@ safety_proof {
        if __verifast_generated_contract_check {
            assert *self |-> ?mode_v;
            close u8_share('b,currentThread,mode_v);
            leak u8_share('b,currentThread,mode_v);
            close Shared_ref_own::<'b,u8>()(currentThread,mode_v);
        }
        if !__verifast_generated_contract_check {assert false;}
        let mode_outcome=call();
        match mode_outcome {
            returning(x)=>{
                if __verifast_generated_contract_check {
                    assert *self |-> ?mode_v;
                    open Shared_ref_own::<'b,u8>()(currentThread,mode_v);
                    open u8_share('b,currentThread,mode_v);
                }
            }
            unwinding=>{}
        }
    } @*/
    {
        //@ open Shared_ref_own::<'b,u8>()(currentThread,v0);
        //@ open u8_share('b,currentThread,v0);
        //@ frac_borrow_mono('b,func_lft,u8_full_borrow_content(currentThread,v0));
        //@ open_frac_borrow(func_lft,u8_full_borrow_content(currentThread,v0),1);
        //@ open [?f]u8_full_borrow_content(currentThread,v0)();
        let result=**self;
        //@ close [f]u8_full_borrow_content(currentThread,v0)();
        //@ close_frac_borrow(f,u8_full_borrow_content(currentThread,v0));
        //@ close u8_share('b,currentThread,v0);
        //@ leak u8_share('b,currentThread,v0);
        //@ close Shared_ref_own::<'b,u8>()(currentThread,v0);
        //@ close u8_own(currentThread,result);
        result
    }
}
fn main() {}
