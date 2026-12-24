pub fn probe(callback: for<'a> fn(&'a u8)->bool, first: &'static u8) -> bool { callback(first) }
