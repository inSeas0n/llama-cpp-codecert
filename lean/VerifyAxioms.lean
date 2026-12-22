import LlamaCppCodeCert

/-
  VerifyAxioms.lean — Exhaustive Pure-Init `#guard_msgs` Axiom Audit
  Pins all 89 public project-owned theorems (41 Proofs + 48 BugInjection) strictly
  within <= {propext} (0 Classical.choice, 0 Quot.sound, 0 sorryAx, 0 native_decide).
-/

/-- info: 'LlamaCppCodeCert.Proofs.l01_ggufHeader_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l01_ggufHeader_sound
/-- info: 'LlamaCppCodeCert.Proofs.l01_ggufHeader_rejects_short_file' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l01_ggufHeader_rejects_short_file
/-- info: 'LlamaCppCodeCert.Proofs.l01_ggufHeader_rejects_v1_and_v0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l01_ggufHeader_rejects_v1_and_v0
/-- info: 'LlamaCppCodeCert.Proofs.l01_ggufHeader_rejects_negative_counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l01_ggufHeader_rejects_negative_counts
/-- info: 'LlamaCppCodeCert.Proofs.l02_ggufStr_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l02_ggufStr_sound
/-- info: 'LlamaCppCodeCert.Proofs.l02_ggufStr_subwindow_contained' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l02_ggufStr_subwindow_contained
/-- info: 'LlamaCppCodeCert.Proofs.l02_ggufStr_key_rejects_nul_byte' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l02_ggufStr_key_rejects_nul_byte
/-- info: 'LlamaCppCodeCert.Proofs.l02_ggufStr_tensorName_bounded' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l02_ggufStr_tensorName_bounded
/-- info: 'LlamaCppCodeCert.Proofs.l03_ggufArray_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l03_ggufArray_sound
/-- info: 'LlamaCppCodeCert.Proofs.l03_ggufArray_rejects_nested_array' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l03_ggufArray_rejects_nested_array
/-- info: 'LlamaCppCodeCert.Proofs.l03_ggufArray_prefix_slice_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l03_ggufArray_prefix_slice_safe
/-- info: 'LlamaCppCodeCert.Proofs.l08_tensorSpan_subwindow_in_file' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l08_tensorSpan_subwindow_in_file
/-- info: 'LlamaCppCodeCert.Proofs.l08_tensorSpan_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l08_tensorSpan_sound
/-- info: 'LlamaCppCodeCert.Proofs.l08_adjacent_tensors_disjoint' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l08_adjacent_tensors_disjoint
/-- info: 'LlamaCppCodeCert.Proofs.l09_rpcFrameRegion_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l09_rpcFrameRegion_sound
/-- info: 'LlamaCppCodeCert.Proofs.l09_rpcFrame_header_payload_partition' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l09_rpcFrame_header_payload_partition
/-- info: 'LlamaCppCodeCert.Proofs.l09_rpcRegion_rejects_overlapping_2d' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l09_rpcRegion_rejects_overlapping_2d
/-- info: 'LlamaCppCodeCert.Proofs.l11_vocabBounds_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l11_vocabBounds_sound
/-- info: 'LlamaCppCodeCert.Proofs.l11_vocab_lstrip_partition_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l11_vocab_lstrip_partition_safe
/-- info: 'LlamaCppCodeCert.Proofs.l11_vocab_rejects_short_scores_or_neg_token' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l11_vocab_rejects_short_scores_or_neg_token
/-- info: 'LlamaCppCodeCert.Proofs.l04_ggufAlignPad_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l04_ggufAlignPad_sound
/-- info: 'LlamaCppCodeCert.Proofs.l04_ggmlPad_ge_self_and_aligned' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l04_ggmlPad_ge_self_and_aligned
/-- info: 'LlamaCppCodeCert.Proofs.l04_alignPad_abstract_sign_chain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l04_alignPad_abstract_sign_chain
/-- info: 'LlamaCppCodeCert.Proofs.l05_tensorShape_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l05_tensorShape_sound
/-- info: 'LlamaCppCodeCert.Proofs.l05_tensorShape_abstract_nonneg_product' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l05_tensorShape_abstract_nonneg_product
/-- info: 'LlamaCppCodeCert.Proofs.l05_tensorShape_positive_dims_strict_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l05_tensorShape_positive_dims_strict_pos
/-- info: 'LlamaCppCodeCert.Proofs.l05_tensorShape_rejects_negative_dim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l05_tensorShape_rejects_negative_dim
/-- info: 'LlamaCppCodeCert.Proofs.l06_tensorStrideBytes_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l06_tensorStrideBytes_sound
/-- info: 'LlamaCppCodeCert.Proofs.l06_tensorStride_abstract_pos_chain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l06_tensorStride_abstract_pos_chain
/-- info: 'LlamaCppCodeCert.Proofs.l06_tensorStride_strict_growth' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l06_tensorStride_strict_growth
/-- info: 'LlamaCppCodeCert.Proofs.l06_rpcTensorNbytes_non_overflow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l06_rpcTensorNbytes_non_overflow
/-- info: 'LlamaCppCodeCert.Proofs.l07_quantBlock_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l07_quantBlock_sound
/-- info: 'LlamaCppCodeCert.Proofs.l07_quantBlock_exact_block_reconstruct' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l07_quantBlock_exact_block_reconstruct
/-- info: 'LlamaCppCodeCert.Proofs.l07_quantBlock_abstract_sign_and_row_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l07_quantBlock_abstract_sign_and_row_mono
/-- info: 'LlamaCppCodeCert.Proofs.l07_quantBlock_rejects_zero_block_or_unaligned' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l07_quantBlock_rejects_zero_block_or_unaligned
/-- info: 'LlamaCppCodeCert.Proofs.l10_rpcGraphDag_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l10_rpcGraphDag_sound
/-- info: 'LlamaCppCodeCert.Proofs.l10_rpcGraphDag_abstract_topo_gaps_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l10_rpcGraphDag_abstract_topo_gaps_pos
/-- info: 'LlamaCppCodeCert.Proofs.l10_rpcGraphDag_rejects_custom_client_ptrs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l10_rpcGraphDag_rejects_custom_client_ptrs
/-- info: 'LlamaCppCodeCert.Proofs.l12_mmapSpanAlign_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l12_mmapSpanAlign_sound
/-- info: 'LlamaCppCodeCert.Proofs.l12_mmapSpan_subrange_transitive_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l12_mmapSpan_subrange_transitive_safe
/-- info: 'LlamaCppCodeCert.Proofs.master_l01_through_l12_all_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.master_l01_through_l12_all_safe
/-- info: 'LlamaCppCodeCert.BugInjection.L01.l01_patched_accepts_benign' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L01.l01_patched_accepts_benign
/-- info: 'LlamaCppCodeCert.BugInjection.L01.l01_patched_rejects_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L01.l01_patched_rejects_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L01.l01_buggy_accepts_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L01.l01_buggy_accepts_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L01.l01_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L01.l01_buggy_violates_spec
/-- info: 'LlamaCppCodeCert.BugInjection.L02.l02_patched_accepts_benign' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L02.l02_patched_accepts_benign
/-- info: 'LlamaCppCodeCert.BugInjection.L02.l02_patched_rejects_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L02.l02_patched_rejects_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L02.l02_buggy_accepts_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L02.l02_buggy_accepts_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L02.l02_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L02.l02_buggy_violates_spec
/-- info: 'LlamaCppCodeCert.BugInjection.L03.l03_patched_accepts_benign' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L03.l03_patched_accepts_benign
/-- info: 'LlamaCppCodeCert.BugInjection.L03.l03_patched_rejects_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L03.l03_patched_rejects_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L03.l03_buggy_accepts_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L03.l03_buggy_accepts_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L03.l03_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L03.l03_buggy_violates_spec
/-- info: 'LlamaCppCodeCert.BugInjection.L04.l04_patched_accepts_benign' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L04.l04_patched_accepts_benign
/-- info: 'LlamaCppCodeCert.BugInjection.L04.l04_patched_rejects_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L04.l04_patched_rejects_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L04.l04_buggy_accepts_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L04.l04_buggy_accepts_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L04.l04_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L04.l04_buggy_violates_spec
/-- info: 'LlamaCppCodeCert.BugInjection.L05.l05_patched_accepts_benign' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L05.l05_patched_accepts_benign
/-- info: 'LlamaCppCodeCert.BugInjection.L05.l05_patched_rejects_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L05.l05_patched_rejects_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L05.l05_buggy_accepts_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L05.l05_buggy_accepts_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L05.l05_buggy_violates_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L05.l05_buggy_violates_spec
/-- info: 'LlamaCppCodeCert.BugInjection.L06.l06_patched_accepts_benign' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L06.l06_patched_accepts_benign
/-- info: 'LlamaCppCodeCert.BugInjection.L06.l06_patched_rejects_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L06.l06_patched_rejects_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L06.l06_buggy_accepts_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L06.l06_buggy_accepts_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L06.l06_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L06.l06_buggy_violates_spec
/-- info: 'LlamaCppCodeCert.BugInjection.L07.l07_patched_accepts_benign' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L07.l07_patched_accepts_benign
/-- info: 'LlamaCppCodeCert.BugInjection.L07.l07_patched_rejects_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L07.l07_patched_rejects_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L07.l07_buggy_accepts_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L07.l07_buggy_accepts_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L07.l07_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L07.l07_buggy_violates_spec
/-- info: 'LlamaCppCodeCert.BugInjection.L08.l08_patched_accepts_benign' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L08.l08_patched_accepts_benign
/-- info: 'LlamaCppCodeCert.BugInjection.L08.l08_patched_rejects_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L08.l08_patched_rejects_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L08.l08_buggy_accepts_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L08.l08_buggy_accepts_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L08.l08_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L08.l08_buggy_violates_spec
/-- info: 'LlamaCppCodeCert.BugInjection.L09.l09_patched_accepts_benign' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L09.l09_patched_accepts_benign
/-- info: 'LlamaCppCodeCert.BugInjection.L09.l09_patched_rejects_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L09.l09_patched_rejects_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L09.l09_buggy_accepts_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L09.l09_buggy_accepts_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L09.l09_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L09.l09_buggy_violates_spec
/-- info: 'LlamaCppCodeCert.BugInjection.L10.l10_patched_accepts_benign' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L10.l10_patched_accepts_benign
/-- info: 'LlamaCppCodeCert.BugInjection.L10.l10_patched_rejects_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L10.l10_patched_rejects_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L10.l10_buggy_accepts_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L10.l10_buggy_accepts_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L10.l10_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L10.l10_buggy_violates_spec
/-- info: 'LlamaCppCodeCert.BugInjection.L11.l11_patched_accepts_benign' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L11.l11_patched_accepts_benign
/-- info: 'LlamaCppCodeCert.BugInjection.L11.l11_patched_rejects_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L11.l11_patched_rejects_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L11.l11_buggy_accepts_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L11.l11_buggy_accepts_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L11.l11_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L11.l11_buggy_violates_spec
/-- info: 'LlamaCppCodeCert.BugInjection.L12.l12_patched_accepts_benign' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L12.l12_patched_accepts_benign
/-- info: 'LlamaCppCodeCert.BugInjection.L12.l12_patched_rejects_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L12.l12_patched_rejects_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L12.l12_buggy_accepts_attack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L12.l12_buggy_accepts_attack
/-- info: 'LlamaCppCodeCert.BugInjection.L12.l12_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L12.l12_buggy_violates_spec
