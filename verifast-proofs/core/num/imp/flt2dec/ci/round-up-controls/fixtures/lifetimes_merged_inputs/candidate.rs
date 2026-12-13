pub fn probe(callback: for<'a> fn(&'a u8,&'a u8)->&'a u8, first: &u8, second: &u8) -> u8 { *callback(first,second) }
