mod boolean;
mod pointer;
mod readonly;
#[path = "u32.rs"] mod word;
mod width;

fn main() {
    for initial in [0, 41, u32::MAX] {
        for read in [false, true] {
            unsafe { word::borrowed_pair(read, initial) };
        }
        assert_eq!(unsafe { readonly::u32_readonly_pair(initial) }, (initial, 99));
    }
    for initial in [false, true] {
        for mode in 0..3 {
            let (value, byte) = unsafe { boolean::bool_pair(mode, initial) };
            assert_eq!(byte, value as u8);
            if mode == 2 { assert_eq!(value, initial); }
        }
        assert_eq!(unsafe { readonly::bool_readonly_pair(initial) }, (initial, !initial));
    }
    let mut byte = 5u8;
    for ptr in [std::ptr::null_mut(), &raw mut byte] {
        assert!(unsafe { pointer::pointer_pair(ptr) }.1);
    }
    for (half, byte) in [(0, 0), (65535, 255), (0x3142, 0x27)] {
        for (mode, expected) in [(0, (0x3e57, 0xa6)), (1, (0x3e57, byte)), (2, (half, byte))] {
            assert_eq!(unsafe { width::width_pair(mode, half, byte) }, expected);
        }
    }
    println!("POSIX worker pairs passed");
}
