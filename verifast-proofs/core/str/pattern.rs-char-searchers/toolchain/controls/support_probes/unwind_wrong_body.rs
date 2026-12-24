struct State<F> { callback: F, position: usize }
/*@
pred_ctor State_own<F>()(t: thread_id_t, s: State<F>) = <F>.own(t, s.callback);
type_pred_def for<F> <State<F>>.own = State_own::<F>;
lem State_drop<F>()
  req State_own::<F>(?t, ?s);
  ens <F>.own(t, s.callback);
{ open State_own::<F>(t,s);  }
lem State_own_mono<F0,F1>()
  req type_interp::<F0>() &*& type_interp::<F1>() &*& State_own::<F0>(?t,?s) &*& is_subtype_of::<F0,F1>() == true;
  ens type_interp::<F0>() &*& type_interp::<F1>() &*& State_own::<F1>(t,State::<F1>{callback:upcast(s.callback),position:upcast(s.position)});
{ open State_own::<F0>(t,s); own_mono::<F0,F1>(t,s.callback); close State_own::<F1>(t,State::<F1>{callback:upcast(s.callback),position:upcast(s.position)}); }
lem State_send<F>(t1:thread_id_t)
  req type_interp::<F>() &*& is_Send(typeid(F)) == true &*& State_own::<F>(?t,?s);
  ens type_interp::<F>() &*& State_own::<F>(t1,s);
{ open State_own::<F>(t,s); Send::send::<F>(t,t1,s.callback);   close State_own::<F>(t1,s); }

@*/
unsafe trait Step {
  fn step(&mut self);
  //@ req thread_token(currentThread) &*& *self |-> ?s0 &*& <Self>.own(currentThread,s0);
  //@ ens thread_token(currentThread) &*& *self |-> ?s1 &*& <Self>.own(currentThread,s1);
  //@ on_unwind_ens thread_token(currentThread) &*& *self |-> ?s1 &*& <Self>.own(currentThread,s1);
}
unsafe impl<F: FnMut()> Step for State<F> {
  fn step(&mut self)
  //@ req thread_token(?t) &*& (*self).callback |-> ?f0 &*& <F>.own(t,f0) &*& (*self).position |-> _;
  //@ ens thread_token(t) &*& (*self).callback |-> ?f1 &*& <F>.own(t,f1) &*& (*self).position |-> 1;
  //@ on_unwind_ens thread_token(t) &*& (*self).callback |-> ?f1 &*& <F>.own(t,f1) &*& (*self).position |-> 1;
  /*@ safety_proof {
    assert *self |-> ?probe_s;
    assert thread_token(?probe_t);
    open <State<F>>.own(probe_t, probe_s);
    open_points_to(self);
    let probe_outcome = call();
    match probe_outcome {
      returning(u) => {
        close_points_to(self);
        assert *self |-> ?probe_s1;
        close <State<F>>.own(probe_t, probe_s1);
      }
      unwinding => {
        close_points_to(self);
        assert *self |-> ?probe_s1;
        close <State<F>>.own(probe_t, probe_s1);
      }
    }
  } @*/
  {
    self.position = 2;
    //@ close_tuple_0_own(t);
    (self.callback)();
    //@ open_tuple_0_own(t);
  }
}
fn main() {}
