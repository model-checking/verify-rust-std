{
    #[cold]
    unsafe fn join_head_and_tail_wrapping<T, A: Allocator>(
        source_deque: &mut VecDeque<T, A>,
        drain_len: usize,
        head_len: usize,
        tail_len: usize,
    )
    /*@
    req *source_deque |-> ?d &*& buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?bytes) &*&
        [?q]lifetime_token(id.lft) &*& 0 < std::mem::size_of::<T>() &*&
        0 <= d.head.0 &*& d.head.0 < cap &*& cap <= isize::MAX &*&
        d.len == head_len &*& 0 < head_len &*& 0 <= drain_len &*& 0 < tail_len &*&
        head_len + drain_len + tail_len <= cap;
    @*/
    /*@
    ens *source_deque |-> d &*& buf_mem(currentThread, d.buf, id, p, cap, ?out) &*&
        [q]lifetime_token(id.lft) &*&
        ring_segments(init_mask::<T>(out, cap), cap,
            if head_len < tail_len { wrap_once(d.head.0 + drain_len, cap) } else { d.head.0 },
            head_len + tail_len) ==
        append(take(head_len, ring_segments(init_mask::<T>(bytes, cap), cap, d.head.0,
                   head_len + drain_len + tail_len)),
               drop(head_len + drain_len, ring_segments(init_mask::<T>(bytes, cap), cap, d.head.0,
                   head_len + drain_len + tail_len)));
    @*/
    //@ on_unwind_ens false;
    {
        //@ let t = currentThread;
        //@ open buf_mem(t, d.buf, id, p, cap, bytes);
        //@ deque_raw_geometry::<T, A>();
        //@ close buf_mem(t, d.buf, id, p, cap, bytes);
        let (src, dst, len);
        if head_len < tail_len {
            //@ open_points_to(source_deque);
            src = source_deque.head;
            //@ close_points_to(source_deque);
            //@ let dst_view = precreate_ref(source_deque);
            //@ init_ref_readonly(dst_view, 1/2);
            dst = source_deque.to_wrapped_index(drain_len);
            //@ end_ref_readonly(dst_view);
            //@ deque_wrap_add_index::<T>(cap, d.head.0, drain_len);
            len = head_len;
        } else {
            //@ let src_view = precreate_ref(source_deque);
            //@ init_ref_readonly(src_view, 1/2);
            src = source_deque.to_wrapped_index(head_len + drain_len);
            //@ end_ref_readonly(src_view);
            //@ deque_wrap_add_index::<T>(cap, d.head.0, head_len + drain_len);
            //@ let dst_view = precreate_ref(source_deque);
            //@ init_ref_readonly(dst_view, 1/2);
            dst = source_deque.to_wrapped_index(head_len);
            //@ end_ref_readonly(dst_view);
            //@ deque_wrap_add_index::<T>(cap, d.head.0, head_len);
            len = tail_len;
        };

        //@ deque_copy_half(cap, src.0, dst.0, len);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            source_deque.wrap_copy(src, dst, len);
        }
        /*@ {
        let original_len = head_len + drain_len + tail_len;
        let new_len = head_len + tail_len;
        let head = d.head.0;
        let new_head = if head_len < tail_len { dst.0 } else { head };
        let old_ring = ring_segments(init_mask::<T>(bytes, cap), cap, head, original_len);
        let out = wrapping_copy_bytes::<T>(bytes, cap, src.0, dst.0, len);
        let new_ring = ring_segments(init_mask::<T>(out, cap), cap, new_head, new_len);
        if head_len < tail_len {
            deque_wrap_offset(cap, head, drain_len, head_len);
            deque_ring_move_run::<T>(bytes, cap, src.0, dst.0, len, head, original_len,
                                      0, new_head, new_len, 0, head_len, true);
            deque_ring_move_run::<T>(bytes, cap, src.0, dst.0, len, head, original_len,
                                      head_len + drain_len, new_head, new_len, head_len, tail_len, false);
        } else {
            deque_ring_move_run::<T>(bytes, cap, src.0, dst.0, len, head, original_len,
                                      0, new_head, new_len, 0, head_len, false);
            deque_ring_move_run::<T>(bytes, cap, src.0, dst.0, len, head, original_len,
                                      head_len + drain_len, new_head, new_len, head_len, tail_len, true);
        }
        std::deque_decode_slot::<T>(bytes, cap, 0);
        deque_wrap_copy_slot::<T>(bytes, cap, src.0, dst.0, len, 0);
        std::deque_decode_slot::<T>(out, cap, 0);
        deque_ring_length(init_mask::<T>(bytes, cap), cap, head, original_len);
        deque_ring_length(init_mask::<T>(out, cap), cap, new_head, new_len);
        length_drop(head_len, new_ring);
        length_drop(head_len + drain_len, old_ring);
        take_length(drop(head_len, new_ring));
        take_length(drop(head_len + drain_len, old_ring));
        append_take_drop_n(new_ring, head_len);
        } @*/
    }
    unsafe { join_head_and_tail_wrapping(source_deque, drain_len, head_len, tail_len) };
}
