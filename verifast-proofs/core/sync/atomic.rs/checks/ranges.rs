/*@
inductive kind = atomic_read | atomic_write | plain_read | plain_write;
inductive classification = permitted | ordinary_race | mixed_size;
fix writes(k: kind) -> bool { k == atomic_write || k == plain_write }
fix ordinary(k: kind) -> bool { k == plain_read || k == plain_write }
fix classify(a: i32, n: i32, op: kind, b: i32, m: i32, other: kind, ordered: bool) -> classification {
    if ordered || a + n <= b || b + m <= a || !(writes(op) || writes(other)) { permitted }
    else if ordinary(op) || ordinary(other) { ordinary_race }
    else if a != b || n != m { mixed_size }
    else { permitted }
}

fix cas_kind(success: bool) -> kind { if success { atomic_write } else { atomic_read } }


// Addresses are coordinates in one live allocation, widened before adding
// lengths. The shared-byte witness comes from the actual two access ranges.
inductive effect = load_event | store_event | rmw_event | cas_success | cas_failure;
inductive width = one | two | four | eight | sixteen;

fix bytes(w: width) -> i32 {
    match w { one => 1, two => 2, four => 4, eight => 8, sixteen => 16 }
}

fix access_kind(e: effect) -> kind {
    match e {
        load_event => atomic_read,
        store_event => atomic_write,
        rmw_event => atomic_write,
        cas_success => cas_kind(true),
        cas_failure => cas_kind(false)
    }
}

lem aligned_gap(a: i128, b: i128, n: i128)
    req 0 <= a &*& a < b &*& 0 < n &*& a % n == 0 &*& b % n == 0;
    ens a + n <= b;
{
    div_rem_nonneg(a, n);
    div_rem_nonneg(b, n);
    if b/n <= a/n { mul_mono_l(b/n, a/n, n); }
    assert a/n + 1 <= b/n;
    mul_mono_l(a/n + 1, b/n, n);
}

lem disjoint_at_byte(a: i128, n: i32, b: i128, m: i32, at: i128)
    req 0 < n &*& 0 < m &*& (a + n <= b || b + m <= a) == true;
    ens (a <= at && at < a + n && b <= at && at < b + m) == false;
{}

lem same_width(a: i128, b: i128, n: i32, shared: i128, left: effect, right: effect)
    req 0 <= a &*& 0 <= b &*& 0 < n &*& a % n == 0 &*& b % n == 0 &*&
        a <= shared &*& shared < a + n &*& b <= shared &*& shared < b + n;
    ens a == b &*& classify(0, n, access_kind(left), 0, n, access_kind(right), false) == permitted;
{
    if a < b { aligned_gap(a, b, n); }
    if b < a { aligned_gap(b, a, n); }
    match left { load_event => {} store_event => {} rmw_event => {} cas_success => {} cas_failure => {} }
    match right { load_event => {} store_event => {} rmw_event => {} cas_success => {} cas_failure => {} }
}

// A larger naturally aligned power-of-two slot starts and ends on the
// smaller grid. The width and ratio range over all supported integer widths.
lem nested_on_grid(small: i128, unit: width, big: i128, ratio: width, shared: i128)
    req 0 <= small &*& 0 <= big &*& bytes(unit) * bytes(ratio) <= 16 &*&
        small % bytes(unit) == 0 &*& big % (bytes(unit) * bytes(ratio)) == 0 &*&
        small <= shared &*& shared < small + bytes(unit) &*&
        big <= shared &*& shared < big + bytes(unit) * bytes(ratio);
    ens big <= small &*& small + bytes(unit) <= big + bytes(unit) * bytes(ratio);
{
    match unit { one => {} two => {} four => {} eight => {} sixteen => {} }
    match ratio { one => {} two => {} four => {} eight => {} sixteen => {} }
    let n = bytes(unit);
    let pieces = bytes(ratio);
    let total = n * pieces;
    div_rem_nonneg(big, total);
    let start = big / total;
    div_rem_nonneg_unique(big, n, start * pieces, 0);
    div_rem_nonneg_unique(big + total, n, (start + 1) * pieces, 0);
    if small < big { aligned_gap(small, big, n); }
    aligned_gap(small, big + total, n);
}

lem high_address()
    req true;
    ens 0xffffffffffffffff + bytes(one) == 0xfffffffffffffff0 + bytes(sixteen) &*&
        0xfffffffffffffff0 + bytes(sixteen) == 0x10000000000000000;
{
    nested_on_grid(0xffffffffffffffff, one, 0xfffffffffffffff0, sixteen, 0xffffffffffffffff);
    assert 0xfffffffffffffff0 + bytes(sixteen) == 0x10000000000000000;
}

lem ordinary_byte(n: i32, j: i32, e: effect, plain_writes: bool, ordered: bool)
    req 0 < n &*& 0 <= j &*& j < n;
    ens classify(0, n, access_kind(e), j, 1, if plain_writes { plain_write } else { plain_read }, ordered) ==
        if !ordered && (plain_writes || (e != load_event && e != cas_failure)) { ordinary_race } else { permitted };
{
    match e { load_event => {} store_event => {} rmw_event => {} cas_success => {} cas_failure => {} }
}

// Both operations belong to the larger interval and share a byte. No
// unsigned-address end calculation enters the normalized classifier.
lem different_widths(n: i32, m: i32, offset: i32, left: effect, right: effect, ordered: bool)
    req 0 < m &*& m < n &*& 0 <= offset &*& offset + m <= n;
    ens classify(0, n, access_kind(left), offset, m, access_kind(right), ordered) ==
        if !ordered && (left != load_event && left != cas_failure || right != load_event && right != cas_failure) {
            mixed_size
        } else { permitted };
{
    match left { load_event => {} store_event => {} rmw_event => {} cas_success => {} cas_failure => {} }
    match right { load_event => {} store_event => {} rmw_event => {} cas_success => {} cas_failure => {} }
}

lem integer_pair(small: i128, unit: width, big: i128, ratio: width, shared: i128, wide_op: effect, small_op: effect, ordered: bool)
    req 0 <= small &*& 0 <= big &*& bytes(unit) * bytes(ratio) <= 16 &*&
        small % bytes(unit) == 0 &*& big % (bytes(unit) * bytes(ratio)) == 0 &*&
        small <= shared &*& shared < small + bytes(unit) &*&
        big <= shared &*& shared < big + bytes(unit) * bytes(ratio);
    ens big <= small &*& small + bytes(unit) <= big + bytes(unit) * bytes(ratio) &*&
        (ratio != one || big == small) == true &*&
        classify(0, bytes(unit) * bytes(ratio), access_kind(wide_op), small - big, bytes(unit), access_kind(small_op), ordered) ==
            if ratio != one && !ordered && (wide_op != load_event && wide_op != cas_failure || small_op != load_event && small_op != cas_failure) {
                mixed_size
            } else { permitted };
{
    nested_on_grid(small, unit, big, ratio, shared);
    match unit { one => {} two => {} four => {} eight => {} sixteen => {} }
    match ratio {
        one => { same_width(big, small, bytes(unit), shared, wide_op, small_op); }
        two => { different_widths(bytes(unit) * 2, bytes(unit), small - big, wide_op, small_op, ordered); }
        four => { different_widths(bytes(unit) * 4, bytes(unit), small - big, wide_op, small_op, ordered); }
        eight => { different_widths(bytes(unit) * 8, bytes(unit), small - big, wide_op, small_op, ordered); }
        sixteen => { different_widths(bytes(unit) * 16, bytes(unit), small - big, wide_op, small_op, ordered); }
    }
}
@*/
