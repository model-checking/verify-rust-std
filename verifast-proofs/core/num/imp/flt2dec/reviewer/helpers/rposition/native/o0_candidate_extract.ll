; <core::slice::iter::Iter<u8> as core::iter::traits::iterator::Iterator>::rposition::<correspondence::dependency_round_up::round_up::{closure#0}>
define { i64, i64 } @_RINvXs2J_NtNtCs5ZhkG3cinP0_4core5slice4iterINtB7_4IterhENtNtNtNtBb_4iter6traits8iterator8Iterator9rpositionNCNvNtCsfrVlngmbLfR_14correspondence19dependency_round_up8round_up0EB1N_(ptr align 8 %self) unnamed_addr #1 personality ptr @rust_eh_personality !guid !143 {
start:
  %_9 = alloca [8 x i8], align 8
  %i = alloca [8 x i8], align 8
  %n = alloca [8 x i8], align 8
  %_0 = alloca [16 x i8], align 8
  %predicate = alloca [0 x i8], align 1
  br label %bb2

bb2:                                              ; preds = %start
  %0 = getelementptr inbounds i8, ptr %self, i64 8
  %_6 = load ptr, ptr %0, align 8
  %subtracted = load ptr, ptr %self, align 8
  br label %bb17

bb17:                                             ; preds = %bb2
  br label %bb18

bb18:                                             ; preds = %bb17
  br label %bb19

bb19:                                             ; preds = %bb18
  %1 = ptrtoint ptr %_6 to i64
  %2 = ptrtoint ptr %subtracted to i64
  %3 = sub nuw i64 %1, %2
  %4 = udiv exact i64 %3, 1
  store i64 %4, ptr %n, align 8
  br label %bb3

bb20:                                             ; No predecessors!
; call core::panicking::panic
  call void @_RNvNtCs5ZhkG3cinP0_4core9panicking5panic(ptr @alloc_ec595fc0e82ef92fc59bd74f68296eae, i64 73, ptr align 8 @alloc_4a879920de38f01c18cd7c9349c6ba91) #11
  unreachable

bb3:                                              ; preds = %bb19
  %5 = load i64, ptr %n, align 8
  store i64 %5, ptr %i, align 8
  br label %bb4

bb4:                                              ; preds = %bb9, %bb3
; call <core::slice::iter::Iter<u8> as core::iter::traits::double_ended::DoubleEndedIterator>::next_back
  %6 = call ptr @_RNvXs2K_NtNtCs5ZhkG3cinP0_4core5slice4iterINtB6_4IterhENtNtNtNtBa_4iter6traits12double_ended19DoubleEndedIterator9next_backCsfrVlngmbLfR_14correspondence(ptr align 8 %self)
  store ptr %6, ptr %_9, align 8
  br label %bb5

bb5:                                              ; preds = %bb4
  %7 = load ptr, ptr %_9, align 8
  %8 = ptrtoint ptr %7 to i64
  %9 = icmp eq i64 %8, 0
  %_10 = select i1 %9, i64 0, i64 1
  %10 = trunc nuw i64 %_10 to i1
  br i1 %10, label %bb6, label %bb10

bb6:                                              ; preds = %bb5
  %x = load ptr, ptr %_9, align 8
  %11 = load i64, ptr %i, align 8
  %12 = sub i64 %11, 1
  store i64 %12, ptr %i, align 8
; call correspondence::dependency_round_up::round_up::{closure#0}
  %_12 = call zeroext i1 @_RNCNvNtCsfrVlngmbLfR_14correspondence19dependency_round_up8round_up0B5_(ptr %predicate, ptr %x)
  br label %bb7

bb10:                                             ; preds = %bb5
  %13 = load i64, ptr @anon.fe376998e55cab59a455fc209822ae64.0, align 8
  %14 = load i64, ptr getelementptr inbounds (i8, ptr @anon.fe376998e55cab59a455fc209822ae64.0, i64 8), align 8
  store i64 %13, ptr %_0, align 8
  %15 = getelementptr inbounds i8, ptr %_0, i64 8
  store i64 %14, ptr %15, align 8
  br label %bb11

bb7:                                              ; preds = %bb6
  br i1 %_12, label %bb8, label %bb9

bb9:                                              ; preds = %bb7
  br label %bb4

bb8:                                              ; preds = %bb7
  %_16 = load i64, ptr %i, align 8
  %16 = load i64, ptr %n, align 8
  %cond = icmp ult i64 %_16, %16
  br label %bb22

bb22:                                             ; preds = %bb8
  %17 = load i64, ptr %i, align 8
  %18 = getelementptr inbounds i8, ptr %_0, i64 8
  store i64 %17, ptr %18, align 8
  store i64 1, ptr %_0, align 8
  br label %bb11

bb11:                                             ; preds = %bb10, %bb22
  %19 = load i64, ptr %_0, align 8
  %20 = getelementptr inbounds i8, ptr %_0, i64 8
  %21 = load i64, ptr %20, align 8
  %22 = insertvalue { i64, i64 } poison, i64 %19, 0
  %23 = insertvalue { i64, i64 } %22, i64 %21, 1
  ret { i64, i64 } %23

bb23:                                             ; No predecessors!
  unreachable

bb1:                                              ; No predecessors!
  unreachable

bb12:                                             ; No predecessors!
  unreachable

bb13:                                             ; No predecessors!
  unreachable

bb15:                                             ; No predecessors!
  unreachable

bb16:                                             ; No predecessors!
  unreachable

bb21:                                             ; No predecessors!
  unreachable
}

; <core::slice::iter::Iter<u8> as core::iter::traits::double_ended::DoubleEndedIterator>::next_back
define ptr @_RNvXs2K_NtNtCs5ZhkG3cinP0_4core5slice4iterINtB6_4IterhENtNtNtNtBa_4iter6traits12double_ended19DoubleEndedIterator9next_backCsfrVlngmbLfR_14correspondence(ptr align 8 %self) unnamed_addr #1 !guid !198 {
start:
  %self1 = alloca [8 x i8], align 8
  %_14 = alloca [8 x i8], align 8
  %_2 = alloca [1 x i8], align 1
  %_0 = alloca [8 x i8], align 8
  br label %bb2

bb2:                                              ; preds = %start
  %0 = getelementptr inbounds i8, ptr %self, i64 8
  %_6 = load ptr, ptr %0, align 8
  %_11 = load ptr, ptr %self, align 8
  %1 = icmp eq ptr %_11, %_6
  %2 = zext i1 %1 to i8
  store i8 %2, ptr %_2, align 1
  br label %bb3

bb3:                                              ; preds = %bb2
  %3 = load i8, ptr %_2, align 1
  %4 = trunc nuw i8 %3 to i1
  br i1 %4, label %bb4, label %bb5

bb5:                                              ; preds = %bb3
  br label %bb9

bb4:                                              ; preds = %bb3
  store ptr null, ptr %_0, align 8
  br label %bb6

bb9:                                              ; preds = %bb5
  %self2 = getelementptr inbounds i8, ptr %self, i64 8
  %5 = load ptr, ptr %self2, align 8
  store ptr %5, ptr %self1, align 8
  br label %bb11

bb11:                                             ; preds = %bb9
  br label %bb13

bb13:                                             ; preds = %bb11
  %_24 = load ptr, ptr %self1, align 8
  %_23 = getelementptr inbounds i8, ptr %_24, i64 -1
  store ptr %_23, ptr %self1, align 8
  br label %bb10

bb10:                                             ; preds = %bb13
  %6 = load ptr, ptr %self1, align 8
  store ptr %6, ptr %self2, align 8
  %7 = load ptr, ptr %self2, align 8
  store ptr %7, ptr %_14, align 8
  br label %bb7

bb7:                                              ; preds = %bb10
  %_25 = load ptr, ptr %_14, align 8
  store ptr %_25, ptr %_0, align 8
  br label %bb6

bb6:                                              ; preds = %bb4, %bb7
  %8 = load ptr, ptr %_0, align 8
  ret ptr %8

bb1:                                              ; No predecessors!
  unreachable

bb8:                                              ; No predecessors!
  unreachable

bb12:                                             ; No predecessors!
  unreachable
}

; correspondence::dependency_round_up::round_up::{closure#0}
define hidden zeroext i1 @_RNCNvNtCsfrVlngmbLfR_14correspondence19dependency_round_up8round_up0B5_(ptr %_1, ptr %c) unnamed_addr #1 !guid !144 {
start:
  %value = load i8, ptr %c, align 1
  %_0 = icmp ne i8 %value, 57
  ret i1 %_0
}

; None initializer
@anon.fe376998e55cab59a455fc209822ae64.0 = private unnamed_addr constant <{ [8 x i8], [8 x i8] }> <{ [8 x i8] zeroinitializer, [8 x i8] undef }>, align 8, !guid !3
