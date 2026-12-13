pub fn probe(callback: for<'x,'y> fn(&'x u8,&'y u8)->&'x u8, first: &u8, second: &u8) -> u8 { *callback(first,second) }
