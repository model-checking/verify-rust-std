use crate::mem::{MaybeUninit, SizedTypeProperties};
use crate::ptr;

type BufType = [usize; 32];

/// Rotates the range `[mid-left, mid+right)` such that the element at `mid` becomes the first
/// element. Equivalently, rotates the range `left` elements to the left or `right` elements to the
/// right.
///
/// # Safety
///
/// The specified range must be valid for reading and writing.
#[inline]
pub(super) const unsafe fn ptr_rotate<T>(left: usize, mid: *mut T, right: usize)
/*@
req thread_token(?t) &*&
    0 <= left &*& 0 <= right &*&
    (left + right) * std::mem::size_of::<T>() <= isize::MAX &*&
    0 <= ((mid - left) as usize) &*&
    ((mid - left) as usize) % std::mem::align_of::<T>() == 0 &*&
    array::<T>(mid - left, left + right, ?elems) &*&
    foreach(elems, own::<T>(t));
ens thread_token(t) &*&
    array::<T>(mid - left, left + right, ?elems2) &*&
    foreach(elems2, own::<T>(t));
@*/
{
    if T::IS_ZST {
        return;
    }
    // abort early if the rotate is a no-op
    if (left == 0) || (right == 0) {
        return;
    }

    //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
    //@ std::alloc::is_valid_layout_size_of_align_of::<usize>();
    //@ std::array_type_layout::<usize, 4>();
    //@ std::array_type_layout::<usize, 32>();
    //@ let p0 = mid - left;
    //@ div_rem_nonneg(isize::MAX, std::mem::size_of::<T>());
    //@ let max_n = isize::MAX / std::mem::size_of::<T>();
    //@ if left + right > max_n { mul_mono_l(max_n + 1, left + right, std::mem::size_of::<T>()); }

    // For huge slices, GCD has poor locality because it jumps by large element-sized
    // strides and carries a large temporary. Since rotation only permutes raw storage,
    // a large element whose size/alignment permits it can instead be viewed as multiple
    // `MaybeUninit<usize>` words. This makes dispatch choose the contiguous swap algorithm,
    // which has much better cache/TLB locality.
    if !cfg!(feature = "optimize_for_size") //~allow_dead_code
        && size_of::<T>() > size_of::<[usize; 4]>()
        && size_of::<T>() % size_of::<usize>() == 0
        && align_of::<T>() >= align_of::<usize>()
    {
        let ratio = size_of::<T>() / size_of::<usize>();
        //@ div_rem_nonneg(std::mem::size_of::<T>(), std::mem::size_of::<usize>());
        //@ assert ratio * std::mem::size_of::<usize>() == std::mem::size_of::<T>();
        //@ assert ratio >= 5;
        //@ mul_assoc(left, ratio, std::mem::size_of::<usize>());
        //@ mul_assoc(right, ratio, std::mem::size_of::<usize>());
        //@ mul_assoc(left + right, ratio, std::mem::size_of::<usize>());
        //@ mul_mono_l(0, left, std::mem::size_of::<T>());
        //@ mul_mono_l(left, left + right, std::mem::size_of::<T>());
        //@ mul_mono_l(0, right, std::mem::size_of::<T>());
        //@ mul_mono_l(right, left + right, std::mem::size_of::<T>());
        //@ div_rem_nonneg(isize::MAX, std::mem::size_of::<usize>());
        //@ let max_w = isize::MAX / std::mem::size_of::<usize>();
        //@ std::align_pow2_div::<T, usize>();
        //@ mod_trans(p0 as usize, std::mem::align_of::<T>(), std::mem::align_of::<usize>());
        //@ std::type_size_align_multiple::<T>();
        //@ align_ptr_add::<T>(p0, left);
        //@ mod_trans(mid as usize, std::mem::align_of::<T>(), std::mem::align_of::<usize>());
        //@ array_split_own::<T>(t, p0, left + right, left);
        //@ let el = take(left, elems);
        //@ let er = drop(left, elems);
        //@ open array::<T>(p0, left, el);
        //@ close array::<T>(p0, left, el);
        //@ array_to_u8s::<T>(p0, left);
        //@ assert (p0 as *u8)[..left * std::mem::size_of::<T>()] |-?-> ?bs_l;
        //@ open array::<T>(mid, right, er);
        //@ close array::<T>(mid, right, er);
        //@ array_to_u8s::<T>(mid, right);
        //@ assert (mid as *u8)[..right * std::mem::size_of::<T>()] |-?-> ?bs_r;
        //@ let p_mu = (mid as *std::mem::MaybeUninit<usize>) - (left * ratio);
        //@ u8s_to_array_mu::<usize>(p_mu, left * ratio);
        //@ assert array::<std::mem::MaybeUninit<usize>>(p_mu, left * ratio, ?ws_l);
        //@ u8s_to_array_mu::<usize>(mid as *std::mem::MaybeUninit<usize>, right * ratio);
        //@ assert array::<std::mem::MaybeUninit<usize>>(mid as *std::mem::MaybeUninit<usize>, right * ratio, ?ws_r);
        //@ array_join::<std::mem::MaybeUninit<usize>>(p_mu);
        //@ div_rem_nonneg(std::mem::size_of::<[usize; 32]>(), std::mem::size_of::<usize>());

        // SAFETY: this covers exactly the same bytes as `[mid-left, mid+right)` because
        // `ratio * size_of::<usize>() == size_of::<T>()`. The check above guarantees
        // `mid` is aligned for `usize`, and preserving the total byte length introduces
        // no new overflow.
        unsafe { ptr_rotate_dispatch(left * ratio, mid as *mut MaybeUninit<usize>, right * ratio) }

        //@ drop_append(left * ratio, ws_l, ws_r);
        //@ take_append_l(left * ratio, ws_l, ws_r);
        //@ array_split::<std::mem::MaybeUninit<usize>>(p_mu, right * ratio);
        //@ drop_append(right * ratio, ws_r, ws_l);
        //@ take_append_l(right * ratio, ws_r, ws_l);
        //@ std::type_size_align_multiple::<std::mem::MaybeUninit<usize>>();
        //@ align_ptr_add::<std::mem::MaybeUninit<usize>>(p_mu, right * ratio);
        //@ array_mu_to_u8s::<usize>(ws_r, p_mu, bs_r);
        //@ array_mu_to_u8s::<usize>(ws_l, p_mu + right * ratio, bs_l);
        //@ align_ptr_add::<T>(p0, right);
        //@ u8s_to_array::<T>(er, p0, right);
        //@ u8s_to_array::<T>(el, p0 + right, left);
        //@ array_join_own::<T>(t, p0, right, left);
    } else {
        //@ let fast_t = std::mem::size_of::<T>() <= std::mem::size_of::<[usize; 4]>() && std::mem::size_of::<[usize; 32]>() / std::mem::size_of::<T>() >= 12;
    //@ div_rem_nonneg(isize::MAX, std::mem::size_of::<T>());
    //@ mul_mono_l(1, std::mem::size_of::<T>(), isize::MAX / std::mem::size_of::<T>());
        // SAFETY: guaranteed by the caller
        unsafe { ptr_rotate_dispatch(left, mid, right) }
        //@ if fast_t { foreach_rotate_own::<T>(t, elems, left); }
    }
}

/// Chooses between the three rotation algorithms. See the algorithm docs below.
///
/// # Safety
///
/// The specified range must be valid for reading and writing.
#[inline]
const unsafe fn ptr_rotate_dispatch<T>(left: usize, mid: *mut T, right: usize)
/*@
req thread_token(?t) &*&
    0 < std::mem::size_of::<T>() &*& 0 < left &*& 0 < right &*&
    left + right <= isize::MAX / std::mem::size_of::<T>() &*&
    0 <= ((mid - left) as usize) &*&
    ((mid - left) as usize) % std::mem::align_of::<T>() == 0 &*&
    array::<T>(mid - left, left + right, ?elems) &*&
    (if std::mem::size_of::<T>() <= std::mem::size_of::<[usize; 4]>() && std::mem::size_of::<[usize; 32]>() / std::mem::size_of::<T>() >= 12 {
        true
    } else {
        foreach(elems, own::<T>(t))
    });
ens thread_token(t) &*&
    array::<T>(mid - left, left + right, ?elems2) &*&
    (if std::mem::size_of::<T>() <= std::mem::size_of::<[usize; 4]>() && std::mem::size_of::<[usize; 32]>() / std::mem::size_of::<T>() >= 12 {
        elems2 == append(drop(left, elems), take(left, elems))
    } else {
        foreach(elems2, own::<T>(t))
    });
@*/
{
    //@ let fast_t = std::mem::size_of::<T>() <= std::mem::size_of::<[usize; 4]>() && std::mem::size_of::<[usize; 32]>() / std::mem::size_of::<T>() >= 12;
    //@ div_rem_nonneg(isize::MAX, std::mem::size_of::<T>());
    //@ mul_mono_l(1, std::mem::size_of::<T>(), isize::MAX / std::mem::size_of::<T>());
    // `T` is not a zero-sized type, so it's okay to divide by its size.
    if !cfg!(feature = "optimize_for_size") //~allow_dead_code
        // FIXME(const-hack): Use cmp::min when available in const
        && const_min(left, right) <= size_of::<BufType>() / size_of::<T>()
    {
        // SAFETY: guaranteed by the caller
        unsafe { ptr_rotate_memmove(left, mid, right) };
        //@ if !fast_t { foreach_rotate_own::<T>(t, elems, left); }
    } else if !cfg!(feature = "optimize_for_size") //~allow_dead_code
        && ((left + right < 24) || (size_of::<T>() > size_of::<[usize; 4]>()))
    {
        // SAFETY: guaranteed by the caller
        unsafe { ptr_rotate_gcd(left, mid, right) }
    } else {
        // SAFETY: guaranteed by the caller
        unsafe { ptr_rotate_swap(left, mid, right) }
        //@ if !fast_t { foreach_rotate_own::<T>(t, elems, left); }
    }
}

/// Algorithm 1 is used if `min(left, right)` is small enough to fit onto a stack buffer. The
/// `min(left, right)` elements are copied onto the buffer, `memmove` is applied to the others, and
/// the ones on the buffer are moved back into the hole on the opposite side of where they
/// originated.
///
/// # Safety
///
/// The specified range must be valid for reading and writing.
#[inline]
const unsafe fn ptr_rotate_memmove<T>(left: usize, mid: *mut T, right: usize)
/*@
req 0 < std::mem::size_of::<T>() &*& 0 < left &*& 0 < right &*&
    left + right <= isize::MAX / std::mem::size_of::<T>() &*&
    (if right < left { right } else { left }) <= std::mem::size_of::<[usize; 32]>() / std::mem::size_of::<T>() &*&
    0 <= ((mid - left) as usize) &*&
    ((mid - left) as usize) % std::mem::align_of::<T>() == 0 &*&
    array::<T>(mid - left, left + right, ?elems);
ens array::<T>(mid - left, left + right, append(drop(left, elems), take(left, elems)));
@*/
{
    //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
    //@ std::type_size_align_multiple::<T>();
    //@ std::rotate_buf_layout::<T>();
    //@ let sz = std::mem::size_of::<T>();
    //@ div_rem_nonneg(isize::MAX, sz);
    //@ mul_mono_l(left + right, isize::MAX / sz, sz);
    //@ mul_mono_l(0, left, sz);
    //@ mul_mono_l(left, left + right, sz);
    //@ mul_mono_l(0, right, sz);
    //@ mul_mono_l(right, left + right, sz);
    //@ let p0 = mid - left;
    //@ align_ptr_add::<T>(p0, left);
    //@ align_ptr_add::<T>(p0, right);
    // The `[T; 0]` here is to ensure this is appropriately aligned for T
    let mut rawarray = MaybeUninit::<(BufType, [T; 0])>::uninit();
    //@ std::mem::open_MaybeUninit::<([usize; 32], [T; 0])>(&rawarray);
    //@ to_u8s_::<([usize; 32], [T; 0])>(&rawarray as *([usize; 32], [T; 0]));
    //@ assert ((&rawarray) as *u8)[..std::mem::size_of::<([usize; 32], [T; 0])>()] |-?-> ?raw_bs;
    //@ mod_trans((&rawarray) as usize, std::mem::align_of::<([usize; 32], [T; 0])>(), std::mem::align_of::<T>());
    let buf = rawarray.as_mut_ptr() as *mut T;
    // SAFETY: `mid-left <= mid-left+right < mid+right`
    let dim = unsafe { mid.sub(left).add(right) };
    //@ array_split::<T>(p0, left);
    //@ let el = take(left, elems);
    //@ let er = drop(left, elems);
    if left <= right {
        //@ div_rem_nonneg(std::mem::size_of::<[usize; 32]>(), sz);
        //@ mul_mono_l(left, std::mem::size_of::<[usize; 32]>() / sz, sz);
        //@ array__split::<u8>(buf as *u8, left * sz);
        //@ u8s__to_array_::<T>(buf, left);
        // SAFETY:
        //
        // 1) The `if` condition about the sizes ensures `[mid-left; left]` will fit in
        //    `buf` without overflow and `buf` was created just above and so cannot be
        //    overlapped with any value of `[mid-left; left]`
        // 2) [mid-left, mid+right) are all valid for reading and writing and we don't care
        //    about overlaps here.
        // 3) The `if` condition about `left <= right` ensures writing `left` elements to
        //    `dim = mid-left+right` is valid because:
        //    - `buf` is valid and `left` elements were written in it in 1)
        //    - `dim+left = mid-left+right+left = mid+right` and we write `[dim, dim+left)`
        unsafe {
            // 1)
            ptr::copy_nonoverlapping(mid.sub(left), buf, left);
            //@ array_to_array_::<T>(p0);
            //@ array__to_u8s_::<T>(p0, left);
            //@ array_to_u8s::<T>(mid, right);
            //@ assert (mid as *u8)[..right * sz] |-?-> ?bs_r;
                    //@ if left == right { close exists::<option<isize>>(none); } else { close exists::<option<isize>>(some(-left)); }
            // 2)
            ptr::copy(mid, mid.sub(left), right);
            //@ u8s_to_array::<T>(er, p0, right);
            //@ u8s__to_array_::<T>(dim, left);
            // 3)
            ptr::copy_nonoverlapping(buf, dim, left);
        }
        //@ array_join::<T>(p0);
        //@ array_to_array_::<T>(buf);
        //@ array__to_u8s_::<T>(buf, left);
        //@ array__join::<u8>(buf as *u8);
    } else {
        //@ div_rem_nonneg(std::mem::size_of::<[usize; 32]>(), sz);
        //@ mul_mono_l(right, std::mem::size_of::<[usize; 32]>() / sz, sz);
        //@ array__split::<u8>(buf as *u8, right * sz);
        //@ u8s__to_array_::<T>(buf, right);
        // SAFETY: same reasoning as above but with `left` and `right` reversed
        unsafe {
            ptr::copy_nonoverlapping(mid, buf, right);
            //@ array_to_array_::<T>(mid);
            //@ array__to_u8s_::<T>(mid, right);
            //@ array_to_u8s::<T>(p0, left);
            //@ assert (p0 as *u8)[..left * sz] |-?-> ?bs_l;
                    //@ close exists::<option<isize>>(some(right));
            ptr::copy(mid.sub(left), dim, left);
            //@ u8s_to_array::<T>(el, dim, left);
            //@ u8s__to_array_::<T>(p0, right);
            ptr::copy_nonoverlapping(buf, mid.sub(left), right);
        }
        //@ array_join::<T>(p0);
        //@ array_to_array_::<T>(buf);
        //@ array__to_u8s_::<T>(buf, right);
        //@ array__join::<u8>(buf as *u8);
    }
    //@ from_u8s_::<([usize; 32], [T; 0])>(&rawarray as *([usize; 32], [T; 0]));
    //@ std::mem::close_MaybeUninit_::<([usize; 32], [T; 0])>(&rawarray);
}

/// Algorithm 2 is used for small values of `left + right` or for large `T`. The elements
/// are moved into their final positions one at a time starting at `mid - left` and advancing by
/// `right` steps modulo `left + right`, such that only one temporary is needed. Eventually, we
/// arrive back at `mid - left`. However, if `gcd(left + right, right)` is not 1, the above steps
/// skipped over elements. For example:
/// ```text
/// left = 10, right = 6
/// the `^` indicates an element in its final place
/// 6 7 8 9 10 11 12 13 14 15 . 0 1 2 3 4 5
/// after using one step of the above algorithm (The X will be overwritten at the end of the round,
/// and 12 is stored in a temporary):
/// X 7 8 9 10 11 6 13 14 15 . 0 1 2 3 4 5
///               ^
/// after using another step (now 2 is in the temporary):
/// X 7 8 9 10 11 6 13 14 15 . 0 1 12 3 4 5
///               ^                 ^
/// after the third step (the steps wrap around, and 8 is in the temporary):
/// X 7 2 9 10 11 6 13 14 15 . 0 1 12 3 4 5
///     ^         ^                 ^
/// after 7 more steps, the round ends with the temporary 0 getting put in the X:
/// 0 7 2 9 4 11 6 13 8 15 . 10 1 12 3 14 5
/// ^   ^   ^    ^    ^       ^    ^    ^
/// ```
/// Fortunately, the number of skipped over elements between finalized elements is always equal, so
/// we can just offset our starting position and do more rounds (the total number of rounds is the
/// `gcd(left + right, right)` value). The end result is that all elements are finalized once and
/// only once.
///
/// Algorithm 2 can be vectorized by chunking and performing many rounds at once, but there are too
/// few rounds on average until `left + right` is enormous, and the worst case of a single
/// round is always there.
///
/// # Safety
///
/// The specified range must be valid for reading and writing.
#[inline]
const unsafe fn ptr_rotate_gcd<T>(left: usize, mid: *mut T, right: usize)
/*@
req thread_token(?t) &*&
    0 < std::mem::size_of::<T>() &*& 0 < left &*& 0 < right &*&
    left + right <= isize::MAX / std::mem::size_of::<T>() &*&
    array::<T>(mid - left, left + right, ?elems) &*&
    foreach(elems, own::<T>(t));
ens thread_token(t) &*&
    array::<T>(mid - left, left + right, ?elems2) &*&
    foreach(elems2, own::<T>(t));
@*/
{
    //@ let n = left + right;
    //@ let sz = std::mem::size_of::<T>();
    //@ div_rem_nonneg(isize::MAX, sz);
    //@ mul_mono_l(n, isize::MAX / sz, sz);
    //@ mul_mono_l(0, left, sz);
    //@ mul_mono_l(left, n, sz);
    // Algorithm 2
    // Microbenchmarks indicate that the average performance for random shifts is better all
    // the way until about `left + right == 32`, but the worst case performance breaks even
    // around 16. 24 was chosen as middle ground. If the size of `T` is larger than 4
    // `usize`s, this algorithm also outperforms other algorithms.
    // SAFETY: callers must ensure `mid - left` is valid for reading and writing.
    let x = unsafe { mid.sub(left) };
    //@ array_extract_elem_own::<T>(t, x, n, 0);
    //@ open array::<T>(x, 0, ?e0_empty);
    //@ open foreach(e0_empty, own::<T>(t));
    // beginning of first round
    // SAFETY: see previous comment.
    let mut tmp: T = unsafe { x.read() };
    let mut i = right;
    // `gcd` can be found before hand by calculating `gcd(left + right, right)`,
    // but it is faster to do one loop which calculates the gcd as a side effect, then
    // doing the rest of the chunk
    let mut gcd = right;
    // benchmarks reveal that it is faster to swap temporaries all the way through instead
    // of reading one temporary once, copying backwards, and then writing that temporary at
    // the very end. This is possibly due to the fact that swapping or replacing temporaries
    // uses only one memory address in the loop instead of needing to manage two.
    loop {
        /*@
        inv thread_token(t) &*& lifetime_token(func_lft) &*&
            0 < i &*& i < n &*&
            0 < gcd &*& gcd <= right &*&
            (if i < left { gcd <= left } else { gcd <= i }) &*&
            *x |-> _ &*& <T>.own(t, tmp) &*&
            array::<T>(x + 1, n - 1, ?e_rest) &*& foreach(e_rest, own::<T>(t));
        @*/
        // [long-safety-expl]
        // SAFETY: callers must ensure `[left, left+mid+right)` are all valid for reading and
        // writing.
        //
        // - `i` start with `right` so `mid-left <= x+i = x+right = mid-left+right < mid+right`
        // - `i <= left+right-1` is always true
        //   - if `i < left`, `right` is added so `i < left+right` and on the next
        //     iteration `left` is removed from `i` so it doesn't go further
        //   - if `i >= left`, `left` is removed immediately and so it doesn't go further.
        // - overflows cannot happen for `i` since the function's safety contract ask for
        //   `mid+right-1 = x+left+right` to be valid for writing
        // - underflows cannot happen because `i` must be bigger or equal to `left` for
        //   a subtraction of `left` to happen.
        //
        // So `x+i` is valid for reading and writing if the caller respected the contract
        //@ mul_mono_l(0, i, sz);
        //@ mul_mono_l(i, n, sz);
        //@ array_extract_elem_own::<T>(t, x + 1, n - 1, i - 1);
        //@ let tmp_in = tmp;
        tmp = unsafe { x.add(i).replace(tmp) };
        //@ array_restore_elem_own::<T>(t, x + 1, n - 1, i - 1, tmp_in);
        // instead of incrementing `i` and then checking if it is outside the bounds, we
        // check if `i` will go outside the bounds on the next increment. This prevents
        // any wrapping of pointers or `usize`.
        if i >= left {
            i -= left;
            if i == 0 {
                // end of first round
                // SAFETY: tmp has been read from a valid source and x is valid for writing
                // according to the caller.
                unsafe { x.write(tmp) };
                //@ close array::<T>(x, 0, nil);
                //@ close foreach(nil, own::<T>(t));
                //@ array_restore_elem_own::<T>(t, x, n, 0, tmp);
                break;
            }
            // this conditional must be here if `left + right >= 15`
            if i < gcd {
                gcd = i;
            }
        } else {
            i += right;
        }
    }
    // finish the chunk with more rounds
    // FIXME(const-hack): Use `for start in 1..gcd` when available in const
    let mut start = 1;
    while start < gcd {
        /*@
        inv thread_token(t) &*& lifetime_token(func_lft) &*&
            1 <= start &*& start < gcd &*& gcd <= left &*& gcd <= right &*&
            array::<T>(x, n, ?e_outer) &*& foreach(e_outer, own::<T>(t));
        @*/
        //@ mul_mono_l(0, start, sz);
        //@ mul_mono_l(start, n, sz);
        //@ array_extract_elem_own::<T>(t, x, n, start);
        // SAFETY: `gcd` is at most equal to `right` so all values in `1..gcd` are valid for
        // reading and writing as per the function's safety contract, see [long-safety-expl]
        // above
        tmp = unsafe { x.add(start).read() };
        // [safety-expl-addition]
        //
        // Here `start < gcd` so `start < right` so `i < right+right`: `right` being the
        // greatest common divisor of `(left+right, right)` means that `left = right` so
        // `i < left+right` so `x+i = mid-left+i` is always valid for reading and writing
        // according to the function's safety contract.
        i = start + right;
        loop {
            /*@
            inv thread_token(t) &*& lifetime_token(func_lft) &*&
                1 <= start &*& start < gcd &*& gcd <= left &*& gcd <= right &*&
                0 <= i &*& i < n &*& i != start &*&
                array::<T>(x, start, ?e_pre) &*& foreach(e_pre, own::<T>(t)) &*&
                *(x + start) |-> _ &*& <T>.own(t, tmp) &*&
                array::<T>(x + start + 1, n - start - 1, ?e_suf) &*& foreach(e_suf, own::<T>(t));
            @*/
            //@ mul_mono_l(0, i, sz);
            //@ mul_mono_l(i, n, sz);
            //@ let tmp_in2 = tmp;
            //@ if i < start { array_extract_elem_own::<T>(t, x, start, i); } else { array_extract_elem_own::<T>(t, x + start + 1, n - start - 1, i - start - 1); }
            // SAFETY: see [long-safety-expl] and [safety-expl-addition]
            tmp = unsafe { x.add(i).replace(tmp) };
            //@ if i < start { array_restore_elem_own::<T>(t, x, start, i, tmp_in2); } else { array_restore_elem_own::<T>(t, x + start + 1, n - start - 1, i - start - 1, tmp_in2); }
            if i >= left {
                i -= left;
                if i == start {
                    // SAFETY: see [long-safety-expl] and [safety-expl-addition]
                    unsafe { x.add(start).write(tmp) };
                    //@ array_restore_elem_own::<T>(t, x, n, start, tmp);
                    break;
                }
            } else {
                i += right;
            }
        }

        start += 1;
    }
}

/// Algorithm 3 utilizes repeated swapping of `min(left, right)` elements.
///
/// ///
/// ```text
/// left = 11, right = 4
/// [4 5 6 7 8 9 10 11 12 13 14 . 0 1 2 3]
///                  ^  ^  ^  ^   ^ ^ ^ ^ swapping the right most elements with elements to the left
/// [4 5 6 7 8 9 10 . 0 1 2 3] 11 12 13 14
///        ^ ^ ^  ^   ^ ^ ^ ^ swapping these
/// [4 5 6 . 0 1 2 3] 7 8 9 10 11 12 13 14
/// we cannot swap any more, but a smaller rotation problem is left to solve
/// ```
/// when `left < right` the swapping happens from the left instead.
///
/// # Safety
///
/// The specified range must be valid for reading and writing.
#[inline]
const unsafe fn ptr_rotate_swap<T>(mut left: usize, mut mid: *mut T, mut right: usize)
/*@
req 0 < std::mem::size_of::<T>() &*& 0 < left &*& 0 < right &*&
    left + right <= isize::MAX / std::mem::size_of::<T>() &*&
    0 <= ((mid - left) as usize) &*&
    ((mid - left) as usize) % std::mem::align_of::<T>() == 0 &*&
    array::<T>(mid - left, left + right, ?elems);
ens array::<T>(mid - left, left + right, append(drop(left, elems), take(left, elems)));
@*/
{
    //@ std::type_size_align_multiple::<T>();
    //@ let p0 = mid - left;
    //@ let n = left + right;
    //@ let sz = std::mem::size_of::<T>();
    //@ div_rem_nonneg(isize::MAX, sz);
    //@ mul_mono_l(n, isize::MAX / sz, sz);
    //@ let target = append(drop(left, elems), take(left, elems));
    //@ let pref_len = 0;
    //@ open array::<T>(p0, n, elems);
    //@ close array::<T>(p0, n, elems);
    //@ close array::<T>(p0, 0, nil);
    //@ close array::<T>(p0 + n, 0, nil);
    //@ append_nil(target);
    loop {
        /*@
        inv lifetime_token(func_lft) &*& 0 < left &*& 0 < right &*&
            0 <= pref_len &*& pref_len + left + right <= n &*&
            mid == p0 + pref_len + left &*&
            array::<T>(p0, pref_len, ?e_pref) &*&
            array::<T>(p0 + pref_len, left + right, ?e_mid) &*&
            array::<T>(p0 + pref_len + left + right, n - pref_len - left - right, ?e_suf) &*&
            append(e_pref, append(append(drop(left, e_mid), take(left, e_mid)), e_suf)) == target;
        @*/
        if left >= right {
            // Algorithm 3
            // There is an alternate way of swapping that involves finding where the last swap
            // of this algorithm would be, and swapping using that last chunk instead of swapping
            // adjacent chunks like this algorithm is doing, but this way is still faster.
            loop {
                /*@
                inv lifetime_token(func_lft) &*& 0 < right &*& right <= left &*&
                    0 <= pref_len &*& pref_len + left + right <= n &*&
                    mid == p0 + pref_len + left &*&
                    array::<T>(p0, pref_len, ?ep1) &*&
                    array::<T>(p0 + pref_len, left + right, ?em1) &*&
                    array::<T>(p0 + pref_len + left + right, n - pref_len - left - right, ?es1) &*&
                    append(ep1, append(append(drop(left, em1), take(left, em1)), es1)) == target;
                @*/
                //@ mul_mono_l(0, right, sz);
                //@ mul_mono_l(right, n, sz);
                //@ array_split::<T>(p0 + pref_len, left);
                //@ let ab = take(left, em1);
                //@ let c = drop(left, em1);
                //@ append_take_drop_n(em1, left);
                //@ array_split::<T>(p0 + pref_len, left - right);
                //@ let a = take(left - right, ab);
                //@ let b = drop(left - right, ab);
                //@ append_take_drop_n(ab, left - right);
                //@ align_ptr_add::<T>(p0, pref_len);
                //@ align_ptr_add::<T>(p0 + pref_len, left - right);
                //@ align_ptr_add::<T>(p0 + pref_len, left);
                // SAFETY:
                // `left >= right` so `[mid-right, mid+right)` is valid for reading and writing
                // Subtracting `right` from `mid` each turn is counterbalanced by the addition and
                // check after it.
                unsafe {
                    ptr::swap_nonoverlapping(mid.sub(right), mid, right);
                    mid = mid.sub(right);
                }
                //@ array_join::<T>(p0 + pref_len);
                //@ array_join::<T>(mid + right);
                //@ rotate_swap_step_ge::<T>(ep1, a, b, c, es1, target);
                left -= right;
                if left < right {
                    break;
                }
            }
        } else {
            // Algorithm 3, `left < right`
            loop {
                /*@
                inv lifetime_token(func_lft) &*& 0 < left &*& left <= right &*&
                    0 <= pref_len &*& pref_len + left + right <= n &*&
                    mid == p0 + pref_len + left &*&
                    array::<T>(p0, pref_len, ?ep2) &*&
                    array::<T>(p0 + pref_len, left + right, ?em2) &*&
                    array::<T>(p0 + pref_len + left + right, n - pref_len - left - right, ?es2) &*&
                    append(ep2, append(append(drop(left, em2), take(left, em2)), es2)) == target;
                @*/
                //@ mul_mono_l(0, left, sz);
                //@ mul_mono_l(left, n, sz);
                //@ array_split::<T>(p0 + pref_len, left);
                //@ let a2 = take(left, em2);
                //@ let bc2 = drop(left, em2);
                //@ append_take_drop_n(em2, left);
                //@ array_split::<T>(mid, left);
                //@ let b2 = take(left, bc2);
                //@ let c2 = drop(left, bc2);
                //@ append_take_drop_n(bc2, left);
                //@ align_ptr_add::<T>(p0, pref_len);
                //@ align_ptr_add::<T>(p0 + pref_len, left);
                // SAFETY: `[mid-left, mid+left)` is valid for reading and writing because
                // `left < right` so `mid+left < mid+right`.
                // Adding `left` to `mid` each turn is counterbalanced by the subtraction and check
                // after it.
                unsafe {
                    ptr::swap_nonoverlapping(mid.sub(left), mid, left);
                    mid = mid.add(left);
                }
                //@ array_join::<T>(p0);
                //@ array_join::<T>(p0 + pref_len + left);
                //@ rotate_swap_step_lt::<T>(ep2, a2, b2, c2, es2, target);
                //@ pref_len = pref_len + left;
                right -= left;
                if right < left {
                    break;
                }
            }
        }
        if (right == 0) || (left == 0) {
            //@ assert array::<T>(p0 + pref_len, left + right, ?em_end);
            //@ rotate_edge_zero::<T>(em_end, left);
            //@ array_join::<T>(p0 + pref_len);
            //@ array_join::<T>(p0);
            return;
        }

        // Switch to the buffered algorithm once the smaller side fits in the stack
        // buffer. The swap algorithm is efficient for reducing large blocks, but its
        // tail can degenerate into many small swaps when one side becomes tiny.
        if !cfg!(feature = "optimize_for_size") //~allow_dead_code
            && const_min(left, right) <= size_of::<BufType>() / size_of::<T>()
        {
            //@ align_ptr_add::<T>(p0, pref_len);
            // SAFETY: the remaining range `[mid-left, mid+right)` is a subrange of the
            // original input, so it is valid for reading and writing.
            unsafe { ptr_rotate_memmove(left, mid, right) };
            //@ array_join::<T>(p0 + pref_len);
            //@ array_join::<T>(p0);
            return;
        }
    }
}

// FIXME(const-hack): Use cmp::min when available in const
const fn const_min(left: usize, right: usize) -> usize
//@ req true;
//@ ens result == (if right < left { right } else { left });
{
    if right < left { right } else { left }
}
