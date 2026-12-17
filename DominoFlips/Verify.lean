/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DominoFlips

/-!
# Axiom Verification Audit for `DominoFlips`

Prints the Lean 4 kernel axioms used by the 336 explicitly queried public theorems,
lemmas, and key isomorphisms/equivalences in `DominoFlips` (excluding compiler-generated
auxiliary theorems such as `*.eq_1` and unqueried definitions). A clean pure-kernel audit MUST show
ONLY Lean's standard 3 logical axioms (`propext`, `Classical.choice`, `Quot.sound`)
— NEVER `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
-/

-- 1. Core Board, Domino, Tiling, Flips, Weights, Transpose, and Conjecture (Board.lean) (54 declarations)
#print axioms DominoFlips.isBlue_iff
#print axioms DominoFlips.isBlue_false_iff
#print axioms DominoFlips.isBlue_succ_right
#print axioms DominoFlips.isBlue_succ_left
#print axioms DominoFlips.isBlue_swap
#print axioms DominoFlips.mem_rectBoard
#print axioms DominoFlips.card_rectBoard
#print axioms DominoFlips.mem_youngBoard
#print axioms DominoFlips.isYoungBoard_rectBoard
#print axioms DominoFlips.isYoungBoard_youngBoard
#print axioms DominoFlips.Domino.card_cells
#print axioms DominoFlips.Domino.mem_cells_horiz
#print axioms DominoFlips.Domino.mem_cells_vert
#print axioms DominoFlips.Domino.cells_injective
#print axioms DominoFlips.Domino.transpose_transpose
#print axioms DominoFlips.Domino.transpose_injective
#print axioms DominoFlips.Domino.cells_transpose
#print axioms DominoFlips.mem_allDominoes_of_subset
#print axioms DominoFlips.Tiling.ext
#print axioms DominoFlips.Tiling.doms_subset_allDominoes
#print axioms DominoFlips.Tiling.exists_unique_cover
#print axioms DominoFlips.Tiling.eq_of_mem_cells
#print axioms DominoFlips.Tiling.card_doms_mul_two
#print axioms DominoFlips.Tiling.even_card_of_tiling
#print axioms DominoFlips.rectBoard_odd_isEmpty
#print axioms DominoFlips.rectBoard_3_odd_isEmpty
#print axioms DominoFlips.hPair_biUnion_cells
#print axioms DominoFlips.vPair_biUnion_cells
#print axioms DominoFlips.hPair_disjoint_vPair
#print axioms DominoFlips.hPair_pairwise_disjoint
#print axioms DominoFlips.vPair_pairwise_disjoint
#print axioms DominoFlips.sum_vertWeight_hPair
#print axioms DominoFlips.sum_vertWeight_vPair
#print axioms DominoFlips.sum_horizWeight_vPair
#print axioms DominoFlips.sum_horizWeight_hPair
#print axioms DominoFlips.UpFlipPath.trans
#print axioms DominoFlips.UpFlipPath.snoc
#print axioms DominoFlips.disjoint_sdiff_vPair
#print axioms DominoFlips.disjoint_sdiff_hPair
#print axioms DominoFlips.upFlip_psi
#print axioms DominoFlips.upFlip_totalHorizWeight
#print axioms DominoFlips.upFlipPath_psi
#print axioms DominoFlips.upFlipPath_totalHorizWeight
#print axioms DominoFlips.upFlipPath_length_unique
#print axioms DominoFlips.upFlipPath_acyclic
#print axioms DominoFlips.reachable_of_unique_minimal
#print axioms DominoFlips.Tiling.transpose_transpose
#print axioms DominoFlips.hPair_image_transpose
#print axioms DominoFlips.vPair_image_transpose
#print axioms DominoFlips.upFlip_transpose_iff
#print axioms DominoFlips.upFlipPath_transpose_iff
#print axioms DominoFlips.isUnimodal_iff_no_dip
#print axioms DominoFlips.isUnimodal_reverse
#print axioms DominoFlips.tilingRankCount_eq_rankCountFrom

-- 2. Thurston Height Function, Unique Minimal Tiling, and Grading (Thurston.lean) (21 declarations)
#print axioms DominoFlips.altSign_zero
#print axioms DominoFlips.altSign_succ
#print axioms DominoFlips.altSign_eq_one_or_neg_one
#print axioms DominoFlips.altSign_eq_one_iff_isBlue
#print axioms DominoFlips.altSign_eq_neg_one_iff_not_isBlue
#print axioms DominoFlips.hasH_eq_zero_or_one
#print axioms DominoFlips.hasHLeft_eq_zero_or_one
#print axioms DominoFlips.hasV_eq_zero_or_one
#print axioms DominoFlips.hasVBelow_eq_zero_or_one
#print axioms DominoFlips.cover_indicator_sum
#print axioms DominoFlips.thurstonHeight_succ_left
#print axioms DominoFlips.thurstonHeight_succ_right
#print axioms DominoFlips.thurstonHeight_sub_eq_four_mul
#print axioms DominoFlips.sum_hasHLeft_eq_region_sign
#print axioms DominoFlips.thurstonHeight_eq_of_boundary
#print axioms DominoFlips.eq_of_thurstonHeight_eq
#print axioms DominoFlips.exists_downFlip_of_thurstonHeight_lt
#print axioms DominoFlips.young_unique_minimal_and_graded
#print axioms DominoFlips.tilingRankCount_eq_card_psi
#print axioms DominoFlips.sum_tilingRankCount_eq_card
#print axioms DominoFlips.tilingRankCount_rectBoard_transpose

-- 3. Width-3 Slice Lattice L_k, Bijection, and Hexagon-Chain Poset P_k (Width3Lattice.lean) (48 declarations)
#print axioms DominoFlips.Tri.toInt_injective
#print axioms DominoFlips.Tri.toNat_injective
#print axioms DominoFlips.Tri.toInt_negate
#print axioms DominoFlips.Tri.negate_negate
#print axioms DominoFlips.Tri.le_iff_toInt_le
#print axioms DominoFlips.Tri.lt_iff_toInt_lt
#print axioms DominoFlips.Tri.inf_eq_pos_iff
#print axioms DominoFlips.Tri.inf_eq_neg_iff
#print axioms DominoFlips.Tri.sup_eq_neg_iff
#print axioms DominoFlips.Tri.sup_eq_pos_iff
#print axioms DominoFlips.Width3Vec.ext
#print axioms DominoFlips.Width3Vec.coordSum_bounds
#print axioms DominoFlips.Width3Vec.coordSum_botVec
#print axioms DominoFlips.Width3Vec.coordSum_zeroVec
#print axioms DominoFlips.Width3Vec.coordSum_topVec
#print axioms DominoFlips.Width3Vec.coordSum_negate
#print axioms DominoFlips.Width3Vec.negate_negate
#print axioms DominoFlips.Width3Vec.bond_inf
#print axioms DominoFlips.Width3Vec.bond_sup
#print axioms DominoFlips.Width3Vec.le_iff
#print axioms DominoFlips.Width3Vec.botVec_le
#print axioms DominoFlips.Width3Vec.le_topVec
#print axioms DominoFlips.Width3Vec.coordSum_of_unitStepUp
#print axioms DominoFlips.Width3Vec.lt_of_unitStepUp
#print axioms DominoFlips.Width3Vec.exists_unitStepUp_le
#print axioms DominoFlips.Width3Vec.covBy_iff_unitStepUp
#print axioms DominoFlips.Width3Vec.exists_stepPath_of_le
#print axioms DominoFlips.crossPat_zero
#print axioms DominoFlips.crossPat_end
#print axioms DominoFlips.col_transition
#print axioms DominoFlips.crossPat_allowed
#print axioms DominoFlips.crossPat_eq_vecCrossPat
#print axioms DominoFlips.mem_doms_iff_vecDomPred
#print axioms DominoFlips.tilingToVec_injective
#print axioms DominoFlips.mem_vecDoms_iff
#print axioms DominoFlips.vecCrossPat_valid_col
#print axioms DominoFlips.vecToTiling_tilingToVec
#print axioms DominoFlips.tilingToVec_vecToTiling
#print axioms DominoFlips.upFlip_iff_unitStepUp
#print axioms DominoFlips.upFlipPath_of_stepPath
#print axioms DominoFlips.psi_vecToTiling_zeroVec
#print axioms DominoFlips.totalHorizWeight_vecToTiling_zeroVec
#print axioms DominoFlips.width3_rank_and_weights
#print axioms DominoFlips.tilingRankCount_width3_eq_card
#print axioms DominoFlips.tilingRankCount_width3_eq_zero_of_gt
#print axioms DominoFlips.tilingRankCount_width3_transpose
#print axioms DominoFlips.HexOrderIdeal.ext
#print axioms DominoFlips.card_vecToHexIdeal

-- 4. Transfer Matrix T, Generating Function, Recurrences, and A001835 (GeneratingFunction.lean) (60 declarations)
#print axioms DominoFlips.qPow_zero
#print axioms DominoFlips.qPow_add
#print axioms DominoFlips.qPow_sub
#print axioms DominoFlips.coeff_qPow
#print axioms DominoFlips.coeff_sum_LPoly
#print axioms DominoFlips.coeff_add_LPoly
#print axioms DominoFlips.coeff_sub_LPoly
#print axioms DominoFlips.coeff_neg_LPoly
#print axioms DominoFlips.coeff_C_mul_LPoly
#print axioms DominoFlips.coeff_natCast_mul_LPoly
#print axioms DominoFlips.coeff_qPow_mul
#print axioms DominoFlips.cPoly_eq_uPoly
#print axioms DominoFlips.blockPoly_zero
#print axioms DominoFlips.blockPoly_one
#print axioms DominoFlips.blockPoly_two
#print axioms DominoFlips.coeff_blockPoly
#print axioms DominoFlips.blockPoly_succ
#print axioms DominoFlips.blockPoly_mul_of_le
#print axioms DominoFlips.isBlockNonneg_zero
#print axioms DominoFlips.isBlockNonneg_blockPoly
#print axioms DominoFlips.isBlockNonneg_add
#print axioms DominoFlips.isBlockNonneg_natMul
#print axioms DominoFlips.isBlockNonneg_mul
#print axioms DominoFlips.symm_and_unimodal_of_blockDecomp
#print axioms DominoFlips.blockDecomp_of_symm_diff
#print axioms DominoFlips.tilingRankCount_width3_eq_S_coeff
#print axioms DominoFlips.S_symm
#print axioms DominoFlips.S_eq_split
#print axioms DominoFlips.coordSum_extendLast2
#print axioms DominoFlips.S0_succ
#print axioms DominoFlips.Spos_succ
#print axioms DominoFlips.Sneg_succ
#print axioms DominoFlips.stateVec_succ
#print axioms DominoFlips.stateVec_eq_Tmat_pow
#print axioms DominoFlips.S_eq_Tmat_pow
#print axioms DominoFlips.trace_Tmat
#print axioms DominoFlips.det_Tmat
#print axioms DominoFlips.principalMinors_Tmat
#print axioms DominoFlips.D_succ_eq_Spos_add_Sneg
#print axioms DominoFlips.D_one
#print axioms DominoFlips.D_two
#print axioms DominoFlips.D_recurrence
#print axioms DominoFlips.D_eq_uPoly_mul_V
#print axioms DominoFlips.S_recurrence
#print axioms DominoFlips.S_one
#print axioms DominoFlips.S_eq_sum_D
#print axioms DominoFlips.D_symm
#print axioms DominoFlips.S_powerSeries_identity
#print axioms DominoFlips.evalOne_qPow
#print axioms DominoFlips.evalOne_uPoly
#print axioms DominoFlips.evalOne_cPoly
#print axioms DominoFlips.evalOne_blockPoly_two
#print axioms DominoFlips.evalOne_S_eq_card
#print axioms DominoFlips.evalOne_S_recurrence
#print axioms DominoFlips.card_tiling_width3_recurrence
#print axioms DominoFlips.card_tiling_3x2
#print axioms DominoFlips.card_tiling_3x4
#print axioms DominoFlips.card_tiling_3x6
#print axioms DominoFlips.card_tiling_3x8
#print axioms DominoFlips.no_blockNonneg_3x3_matrix

-- 5. Signed Matchings, Admissible UM-Words, Four-Type Involution, Width-3 Main Theorem, and A1 (UMWords.lean) (30 declarations)
#print axioms DominoFlips.StepWord.prefixHeight_zero
#print axioms DominoFlips.StepWord.prefixHeight_succ
#print axioms DominoFlips.StepWord.prefixHeight_congr
#print axioms DominoFlips.SignedMatching.prefixSum_full
#print axioms DominoFlips.SignedMatching.prefixSum_succ
#print axioms DominoFlips.E_zero
#print axioms DominoFlips.E_one
#print axioms DominoFlips.E_succ_succ
#print axioms DominoFlips.E_odd_recurrence
#print axioms DominoFlips.E_odd_eq_D
#print axioms DominoFlips.E_eq_admissible_stepWords
#print axioms DominoFlips.D_eq_admissible_umwords
#print axioms DominoFlips.flipNegZero_invol
#print axioms DominoFlips.flipPosZero_invol
#print axioms DominoFlips.StepWord.eventFree_iff_events_empty
#print axioms DominoFlips.prefixHeight_nonneg_of_eventFree
#print axioms DominoFlips.eventFree_iff_conditions
#print axioms DominoFlips.D_diff_eq_eventFree
#print axioms DominoFlips.D_coeff_eq_zero_of_abs_ge
#print axioms DominoFlips.D_block_decomp
#print axioms DominoFlips.width3_block_decomp
#print axioms DominoFlips.width3_rank_symm_and_unimodal
#print axioms DominoFlips.width3_rank_symmetric
#print axioms DominoFlips.width3_rank_unimodal
#print axioms DominoFlips.width3_conjecture_holds
#print axioms DominoFlips.width3_transposed_rank_symmetric
#print axioms DominoFlips.width3_transposed_rank_unimodal
#print axioms DominoFlips.eventFreeCount_le_succ
#print axioms DominoFlips.eventFreeCount_pos
#print axioms DominoFlips.D_strictly_decreasing

-- 6. Verified Pure-Kernel Transfer-Matrix DP & Up-Flip Counter (TransferDP.lean) (39 declarations)
#print axioms DominoFlips.cellLt_iff
#print axioms DominoFlips.cellLt_irrefl
#print axioms DominoFlips.cellLt_trans
#print axioms DominoFlips.cellLt_asym
#print axioms DominoFlips.cellLt_ne
#print axioms DominoFlips.cellLt_trichotomy
#print axioms DominoFlips.memSorted_eq_true_iff
#print axioms DominoFlips.mem_frontInsert
#print axioms DominoFlips.toFinset_frontInsert
#print axioms DominoFlips.strictSorted_frontInsert
#print axioms DominoFlips.eq_of_frontCmp_eq
#print axioms DominoFlips.domino_eq_horiz_or_vert_of_min
#print axioms DominoFlips.Tiling.notMem_doms_of_disjoint_board
#print axioms DominoFlips.Tiling.psi_addDomino
#print axioms DominoFlips.polyToLPoly_nil
#print axioms DominoFlips.polyToLPoly_cons
#print axioms DominoFlips.polyToLPoly_one
#print axioms DominoFlips.polyToLPoly_add
#print axioms DominoFlips.polyToLPoly_shift
#print axioms DominoFlips.coeff_polyToLPoly
#print axioms DominoFlips.evalOne_polyToLPoly
#print axioms DominoFlips.coeff_polyToLPoly_eq_zero_of_lt
#print axioms DominoFlips.boardPsiPoly_empty
#print axioms DominoFlips.evalOne_boardPsiPoly
#print axioms DominoFlips.coeff_boardPsiPoly
#print axioms DominoFlips.boardPsiPoly_split_min
#print axioms DominoFlips.mapEval_mapInsert
#print axioms DominoFlips.mapValid_mapInsert
#print axioms DominoFlips.polyToLPoly_dpPoly
#print axioms DominoFlips.youngBoard_dp_rankCounts
#print axioms DominoFlips.mem_rectBoardCells
#print axioms DominoFlips.toFinset_rectBoardCells
#print axioms DominoFlips.strictSorted_rectBoardCells
#print axioms DominoFlips.mem_youngBoardCells
#print axioms DominoFlips.toFinset_youngBoardCells
#print axioms DominoFlips.strictSorted_youngBoardCells
#print axioms DominoFlips.isYoungBoard_youngBoard_of_antitone
#print axioms DominoFlips.upFlipCount_eq_sum_sites
#print axioms DominoFlips.upFlipCount_eq_computeUpFlipCount

-- 7. Worked Examples, Non-Log-Concavity, Asymmetric 4x6, and 40-Square Staircase Dip (Examples.lean) (34 declarations)
#print axioms DominoFlips.rect_2x3_card
#print axioms DominoFlips.rect_2x3_upFlipCount
#print axioms DominoFlips.rect_2x3_rankCountList
#print axioms DominoFlips.rect_2x3_unimodal
#print axioms DominoFlips.rect_3x2_upFlipCount
#print axioms DominoFlips.rect_3x2_rankCountList
#print axioms DominoFlips.rect_3x2_no_real_roots
#print axioms DominoFlips.rect_3x4_upFlipCount
#print axioms DominoFlips.rect_3x4_rankCountList
#print axioms DominoFlips.rect_3x4_not_logConcave
#print axioms DominoFlips.rect_4x4_card
#print axioms DominoFlips.rect_4x4_upFlipCount
#print axioms DominoFlips.rect_4x4_rankCountList
#print axioms DominoFlips.rect_4x4_symmetric
#print axioms DominoFlips.rect_4x4_unimodal
#print axioms DominoFlips.rect_4x4_flat_top
#print axioms DominoFlips.rect_3x6_upFlipCount
#print axioms DominoFlips.rect_3x6_rankCountList
#print axioms DominoFlips.rect_3x6_not_logConcave
#print axioms DominoFlips.S_3_block_stack
#print axioms DominoFlips.rect_3x8_rankCountList
#print axioms DominoFlips.rect_3x8_not_logConcave
#print axioms DominoFlips.S_4_block_stack
#print axioms DominoFlips.rect_4x6_card
#print axioms DominoFlips.rect_4x6_rankCountList
#print axioms DominoFlips.rect_4x6_unimodal
#print axioms DominoFlips.rect_4x6_not_symmetric
#print axioms DominoFlips.staircase40_isYoungBoard
#print axioms DominoFlips.staircase40_card_cells
#print axioms DominoFlips.staircase40_card_tilings
#print axioms DominoFlips.staircase40_rankCountList
#print axioms DominoFlips.staircase40_dip
#print axioms DominoFlips.staircase40_not_unimodal
#print axioms DominoFlips.exists_nonunimodal_youngBoard

-- 8. Forced Palindromy, Rolle/Newton Real-Rootedness Failures, Charpoly, and Lattice Completeness (SymmetryAndRoots.lean) (29 declarations)
#print axioms DominoFlips.rectBoard_tileable_of_even
#print axioms DominoFlips.rectBoard_unique_min_max_and_topRank
#print axioms DominoFlips.tilingRankCount_rectBoard_transpose_uncond
#print axioms DominoFlips.rectBoard_palindromic_of_antiAut
#print axioms DominoFlips.Domino.cells_vReflect
#print axioms DominoFlips.Domino.vReflect_vReflect
#print axioms DominoFlips.Tiling.vReflect_vReflect
#print axioms DominoFlips.upFlip_vReflect_iff
#print axioms DominoFlips.upFlip_hReflect_iff
#print axioms DominoFlips.rectBoard_selfDual_and_palindromic
#print axioms DominoFlips.coeff_rankPolyReal
#print axioms DominoFlips.splits_reverse_real
#print axioms DominoFlips.splits_derivative_real
#print axioms DominoFlips.splits_iterate_derivative_real
#print axioms DominoFlips.quadratic_discriminant_nonneg_of_splits
#print axioms DominoFlips.newton_ineq_of_splits_real
#print axioms DominoFlips.logConcave_of_splits_real
#print axioms DominoFlips.not_splits_of_not_isLogConcave
#print axioms DominoFlips.rect_3x2_not_splits
#print axioms DominoFlips.rect_3x4_not_splits
#print axioms DominoFlips.rect_3x6_not_splits
#print axioms DominoFlips.rect_3x8_not_splits
#print axioms DominoFlips.width3_small_failures
#print axioms DominoFlips.charpoly_Tmat
#print axioms DominoFlips.card_hexagonElem
#print axioms DominoFlips.card_hexagonElem_of_pos
#print axioms DominoFlips.width3_reachable_iff_le
#print axioms DominoFlips.S_eq_centered_rankPoly
#print axioms DominoFlips.width3_transposed_conjecture_holds

-- 9. Key Bijections and Order/Lattice Isomorphisms (5 declarations)
#print axioms DominoFlips.transposeEquiv
#print axioms DominoFlips.vReflectEquiv
#print axioms DominoFlips.hReflectEquiv
#print axioms DominoFlips.tilingEquivWidth3Vec
#print axioms DominoFlips.width3VecOrderIsoHexIdeal

-- 10. Sanity Witnesses, Hexagon Hasse Covers, and Headline Alignment Bundles (PaperDraft2.lean) (11 declarations)
#print axioms DominoFlips.sanity_isBlue_origin
#print axioms DominoFlips.sanity_isBlue_0_1
#print axioms DominoFlips.sanity_vertWeight_0_1
#print axioms DominoFlips.sanity_rect_3x4_rank3
#print axioms DominoFlips.sanity_staircase40_rank13
#print axioms DominoFlips.hexagonElem_covBy_iff
#print axioms DominoFlips.paper_thm1_width3_main
#print axioms DominoFlips.paper_prop2_slice_lattice
#print axioms DominoFlips.paper_lem3_um_involution
#print axioms DominoFlips.paper_prop4_rect_sym_failures
#print axioms DominoFlips.paper_prop5_worked_and_staircase

-- 11. Standalone Palomar ChallengeBridge Main Theorems (ChallengeBridge.lean) (5 declarations)
#print axioms DominoFlips.Challenge.paper_thm1_width3_main
#print axioms DominoFlips.Challenge.paper_prop2_slice_lattice
#print axioms DominoFlips.Challenge.paper_lem3_um_involution
#print axioms DominoFlips.Challenge.paper_prop4_rect_sym_failures
#print axioms DominoFlips.Challenge.paper_prop5_worked_and_staircase

