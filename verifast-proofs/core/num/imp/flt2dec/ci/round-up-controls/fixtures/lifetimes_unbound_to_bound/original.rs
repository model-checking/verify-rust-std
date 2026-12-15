pub fn probe(callback: fn(&'static u8)->bool, first: &'static u8) -> bool { callback(first) }
