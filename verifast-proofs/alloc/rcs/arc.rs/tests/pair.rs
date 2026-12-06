#![no_std]

fn pair<X, Y>(x: X, y: Y) -> (X, Y)
/*@ req thread_token(?t) &*& <X>.own(t, x) &*& <Y>.own(t, y); @*/
/*@ ens thread_token(t) &*& <(X, Y)>.own(t, result); @*/
/*@ on_unwind_ens false; @*/
{
    /*@ close <(X, Y)>.own(t, std_tuple_2_::<X, Y> { 0: x, 1: y }); @*/
    (x, y)
}
