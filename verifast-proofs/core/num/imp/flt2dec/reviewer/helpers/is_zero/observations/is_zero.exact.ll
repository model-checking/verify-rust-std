define noundef zeroext i1 @_RNvMs2_NtNtNtCs5ZhkG3cinP0_4core3num3imp6bignumNtB5_8Big64x207is_zero(ptr noalias nofree noundef readonly align 8 captures(address) dereferenceable(168) %0) unnamed_addr #7 personality ptr @rust_eh_personality !dbg !5880 !guid !5881 {
  tail call void @llvm.experimental.noalias.scope.decl(metadata !5882), !dbg !5885
  %2 = getelementptr inbounds nuw i8, ptr %0, i64 160, !dbg !5886
  %3 = load i64, ptr %2, align 8, !dbg !5886, !alias.scope !5882, !noundef !577
  %4 = icmp ult i64 %3, 21
  br i1 %4, label %6, label %5, !dbg !5888, !prof !2393

5:                                                ; preds = %1
  tail call void @_RNvNtNtCs5ZhkG3cinP0_4core5slice5index16slice_index_fail(i64 noundef 0, i64 noundef %3, i64 noundef 20, ptr noalias nofree noundef readonly align 8 captures(address, read_provenance) dereferenceable(24) @anon.438bd33f81d1b1eba713bf597b6eda2f.92) #51, !dbg !5894, !noalias !5882
  unreachable, !dbg !5894

6:                                                ; preds = %1
  %7 = getelementptr inbounds nuw [8 x i8], ptr %0, i64 %3, !dbg !5895
  br label %8, !dbg !5904

8:                                                ; preds = %11, %6
  %9 = phi ptr [ %12, %11 ], [ %0, %6 ]
  %10 = icmp eq ptr %9, %7, !dbg !5907
  br i1 %10, label %15, label %11, !dbg !5915

11:                                               ; preds = %8
  %12 = getelementptr inbounds nuw i8, ptr %9, i64 8, !dbg !5916
  %13 = load i64, ptr %9, align 8, !dbg !5919, !noalias !5920, !noundef !577
  %14 = icmp eq i64 %13, 0, !dbg !5923
  br i1 %14, label %8, label %15, !dbg !5919

15:                                               ; preds = %11, %8
  ret i1 %10, !dbg !5928
}
