pub fn probe(callback: for<'a,'b> fn(&'a u8,&'b u8)->&'a u8, first: &u8, second: &u8) -> u8 { *callback(first,second) }
