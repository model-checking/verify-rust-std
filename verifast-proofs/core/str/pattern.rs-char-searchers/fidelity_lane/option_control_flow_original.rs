#![allow(dead_code)]
#![feature(never_type)]
use core::ops::ControlFlow;

pub unsafe fn source_option_branch<T>(value:Option<T>)->ControlFlow<Option<!>,T>
 
 
 
{
    match value {
        Some(v) => ControlFlow::Continue(v),
        None => ControlFlow::Break(None),
    }
}

pub unsafe fn source_option_from_residual<T>(residual:Option<!>)->Option<T>
 
 
 
{
    match residual {
        None=>None,
    }
}
fn main() {}
