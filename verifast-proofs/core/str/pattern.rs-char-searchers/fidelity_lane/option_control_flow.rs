#![allow(dead_code)]
#![feature(never_type)]
use core::ops::ControlFlow;

pub unsafe fn source_option_branch<T>(value:Option<T>)->ControlFlow<Option<!>,T>
//@ req true;
//@ ens match value {Option::None=>result==std::ops::ControlFlow::Break(std::option::Option::None),Option::Some(v)=>result==std::ops::ControlFlow::Continue(v)};
//@ on_unwind_ens false;
{
    match value {
        Some(v) => ControlFlow::Continue(v),
        None => ControlFlow::Break(None),
    }
}

pub unsafe fn source_option_from_residual<T>(residual:Option<!>)->Option<T>
//@ req residual==std::option::Option::None;
//@ ens result==std::option::Option::None;
//@ on_unwind_ens false;
{
    match residual {
        None=>None,
    }
}
fn main() {}
