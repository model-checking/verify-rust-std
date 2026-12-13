; <core::slice::iter::Iter<u8> as core::iter::traits::iterator::Iterator>::rposition::<correspondence::dependency_round_up::round_up::{closure#0}>
define hidden { i64, i64 } @_RINvXs2J_NtNtCs5ZhkG3cinP0_4core5slice4iterINtB7_4IterhENtNtNtNtBb_4iter6traits8iterator8Iterator9rpositionNCNvNtCsfrVlngmbLfR_14correspondence19dependency_round_up8round_up0EB1N_(ptr noalias nofree noundef align 8 captures(none) dereferenceable(16) %self) unnamed_addr #0 personality ptr @rust_eh_personality !guid !83 {
start:
  %0 = getelementptr inbounds nuw i8, ptr %self, i64 8
  %_6 = load ptr, ptr %0, align 8, !nonnull !84, !noundef !84
  %subtracted = load ptr, ptr %self, align 8, !nonnull !84, !noundef !84
  %1 = ptrtoint ptr %_6 to i64
  %2 = ptrtoint ptr %subtracted to i64
  %3 = sub nuw i64 %1, %2
  %4 = icmp eq ptr %subtracted, %_6
  br i1 %4, label %bb11, label %bb6

bb4:                                              ; preds = %bb6
  %5 = icmp eq ptr %subtracted, %_23.i
  br i1 %5, label %bb11.loopexit, label %bb6

bb6:                                              ; preds = %start, %bb4
  %i.sroa.0.08 = phi i64 [ %6, %bb4 ], [ %3, %start ]
  %_6.i67 = phi ptr [ %_23.i, %bb4 ], [ %_6, %start ]
  %_23.i = getelementptr inbounds i8, ptr %_6.i67, i64 -1
  %6 = add i64 %i.sroa.0.08, -1
  %value.i = load i8, ptr %_23.i, align 1, !alias.scope !85, !noundef !84
  %_0.i.not = icmp eq i8 %value.i, 57
  br i1 %_0.i.not, label %bb4, label %bb8

bb8:                                              ; preds = %bb6
  store ptr %_23.i, ptr %0, align 8, !alias.scope !88
  %cond = icmp ult i64 %6, %3
  tail call void @llvm.assume(i1 %cond)
  br label %bb11

bb11.loopexit:                                    ; preds = %bb4
  store ptr %_23.i, ptr %0, align 8, !alias.scope !88
  br label %bb11

bb11:                                             ; preds = %bb11.loopexit, %start, %bb8
  %_0.sroa.3.0 = phi i64 [ %6, %bb8 ], [ undef, %start ], [ undef, %bb11.loopexit ]
  %_0.sroa.0.0 = phi i64 [ 1, %bb8 ], [ 0, %start ], [ 0, %bb11.loopexit ]
  %7 = insertvalue { i64, i64 } poison, i64 %_0.sroa.0.0, 0
  %8 = insertvalue { i64, i64 } %7, i64 %_0.sroa.3.0, 1
  ret { i64, i64 } %8
}

; correspondence::dependency_round_up::round_up
define hidden { i1, i8 } @_RNvNtCsfrVlngmbLfR_14correspondence19dependency_round_up8round_up(ptr noalias nofree noundef nonnull captures(address) %d.0, i64 noundef range(i64 0, -9223372036854775808) %d.1) unnamed_addr #6 personality ptr @rust_eh_personality !guid !146 {
start:
  %cond = icmp eq i64 %d.1, 0
  br i1 %cond, label %bb8, label %bb6.i.lr.ph

bb6.i.lr.ph:                                      ; preds = %start
  %_16 = getelementptr inbounds nuw i8, ptr %d.0, i64 %d.1
  br label %bb6.i

bb4.i:                                            ; preds = %bb6.i
  %0 = icmp eq ptr %d.0, %_23.i.i
  br i1 %0, label %bb7, label %bb6.i

bb6.i:                                            ; preds = %bb6.i.lr.ph, %bb4.i
  %i.sroa.0.0.i19 = phi i64 [ %d.1, %bb6.i.lr.ph ], [ %1, %bb4.i ]
  %_6.i6.i18 = phi ptr [ %_16, %bb6.i.lr.ph ], [ %_23.i.i, %bb4.i ]
  %_23.i.i = getelementptr inbounds i8, ptr %_6.i6.i18, i64 -1
  %1 = add nsw i64 %i.sroa.0.0.i19, -1
  %value.i.i = load i8, ptr %_23.i.i, align 1, !alias.scope !147, !noalias !150, !noundef !84
  %_0.i.not.i = icmp eq i8 %value.i.i, 57
  br i1 %_0.i.not.i, label %bb4.i, label %bb3

bb3:                                              ; preds = %bb6.i
  %cond.i = icmp ult i64 %1, %d.1
  tail call void @llvm.assume(i1 %cond.i)
  %2 = getelementptr inbounds nuw i8, ptr %d.0, i64 %1
  %3 = load i8, ptr %2, align 1, !noundef !84
  %4 = add i8 %3, 1
  store i8 %4, ptr %2, align 1
  %_23 = sub nuw nsw i64 %d.1, %i.sroa.0.0.i19
  br label %bb8.sink.split

bb8.sink.split:                                   ; preds = %bb7, %bb3
  %i.sroa.0.0.i.lcssa13.sink = phi i64 [ %i.sroa.0.0.i19, %bb3 ], [ 1, %bb7 ]
  %_23.sink = phi i64 [ %_23, %bb3 ], [ %_33, %bb7 ]
  %_27 = getelementptr inbounds nuw i8, ptr %d.0, i64 %i.sroa.0.0.i.lcssa13.sink
  tail call void @llvm.memset.p0.i64(ptr nonnull align 1 %_27, i8 48, i64 %_23.sink, i1 false)
  br label %bb8

bb8:                                              ; preds = %start, %bb8.sink.split
  %5 = phi i1 [ true, %start ], [ %_0.i.not.i, %bb8.sink.split ]
  %result.sroa.4.0 = phi i8 [ 49, %start ], [ 48, %bb8.sink.split ]
  %6 = insertvalue { i1, i8 } poison, i1 %5, 0
  %7 = insertvalue { i1, i8 } %6, i8 %result.sroa.4.0, 1
  ret { i1, i8 } %7

bb7:                                              ; preds = %bb4.i
  store i8 49, ptr %d.0, align 1
  %_33 = add nsw i64 %d.1, -1
  br label %bb8.sink.split
}
