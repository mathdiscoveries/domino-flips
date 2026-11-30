/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DominoFlips.UMWords
public import DominoFlips.TransferDP
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic

/-!
# Worked Examples, Exact Small Rectangles, Non-Log-Concavity, and the 40-Square Staircase Counterexample

Proves **unconditionally in pure-kernel Lean 4** against the actual domino tiling type `Tiling B`,
oriented flip relation `UpFlip B`, and flip-rank counts `tilingRankCount B`:

1. **Worked Examples from the catalog**:
   - `2 × 3`: 3 tilings, 2 up-flips, rank counts `[1, 1, 1]`, symmetric & unimodal.
   - `3 × 2`: 3 tilings, 2 up-flips, rank counts `[1, 1, 1]`, non-real-rooted (`∀ x : ℝ, x² + x + 1 ≠ 0`).
   - `3 × 4`: 11 tilings, 14 up-flips, rank counts `[1, 1, 2, 3, 2, 1, 1]`, unimodal, not log-concave.
   - `4 × 4`: 36 tilings, 70 up-flips, rank counts `[1, 1, 2, 5, 6, 6, 6, 5, 2, 1, 1]` (flat top), symmetric & unimodal.
   - `3 × 6`: 41 tilings, 78 up-flips, rank counts `[1, 2, 3, 5, 6, 7, 6, 5, 3, 2, 1]`,
     exact block stack `S 3 = [11] + [9] + [7] + 2[5] + [3] + [1]`, not log-concave.
   - `3 × 8`: 153 tilings, rank counts `[1, 3, 5, 9, 13, 16, 19, 21, 19, 16, 13, 9, 5, 3, 1]`,
     exact block stack `S 4 = [15] + 2[13] + 2[11] + 4[9] + 4[7] + 3[5] + 3[3] + 2[1]`, not log-concave.
   - `4 × 6`: 281 tilings, rank counts `[1, 2, 3, 7, 11, 16, 24, 31, 35, 35, 34, 29, 20, 14, 10, 5, 2, 1, 1]`,
     unimodal yet **asymmetric** (`¬ IsSymmetric`).
2. **Sharp Non-Unimodal Staircase Counterexample**:
   - `staircase40 := youngBoard [8, 7, 6, 6, 6, 6, 1]`: 40 squares, downward-closed Young diagram,
     580 tilings, exact rank counts
     `[1, 1, 2, 5, 8, 11, 16, 23, 29, 34, 40, 47, 49, 48, 49, 47, 40, 34, 29, 23, 16, 11, 8, 5, 2, 1, 1]`,
     exhibiting the dip `49, 48, 49` at ranks `12, 13, 14` and proving `¬ IsUnimodal` unconditionally!
-/

@[expose] public section

namespace DominoFlips

/-! ## Helper for Deciding `IsUnimodal` on Explicit Concrete Lists -/

private theorem isUnimodal_of_peak {l : List ℕ} (m : ℕ)
    (hup : ∀ i : Fin l.length, ∀ j : Fin l.length, i.val ≤ j.val → j.val ≤ m → l[i.val] ≤ l[j.val])
    (hdn : ∀ i : Fin l.length, ∀ j : Fin l.length, m ≤ i.val → i.val ≤ j.val → l[j.val] ≤ l[i.val]) :
    IsUnimodal l :=
  ⟨m,
   fun i j hj hij hjm => hup ⟨i, lt_of_le_of_lt hij hj⟩ ⟨j, hj⟩ hij hjm,
   fun i j hj hij hmi => hdn ⟨i, lt_of_le_of_lt hij hj⟩ ⟨j, hj⟩ hmi hij⟩

private theorem not_isLogConcave_of_triple {l : List ℕ} (i : ℕ) (hi : i + 2 < l.length)
    (hfail : l[i + 1] * l[i + 1] < l[i] * l[i + 2]) : ¬ IsLogConcave l := by
  intro hlc
  have := hlc i hi
  omega

/-! ## Exact Single-Evaluation Transfer-DP Certificates (Pure Kernel `rfl`) -/

private theorem dpPoly_2x3 :
    dpPoly (rectBoardCells 2 3) = [(-2, 1), (-1, 1), (0, 1)] := rfl

private theorem dpPoly_3x2 :
    dpPoly (rectBoardCells 3 2) = [(-1, 1), (0, 1), (1, 1)] := rfl

private theorem dpPoly_3x4 :
    dpPoly (rectBoardCells 3 4) =
      [(-3, 1), (-2, 1), (-1, 2), (0, 3), (1, 2), (2, 1), (3, 1)] := rfl

private theorem dpPoly_4x4 :
    dpPoly (rectBoardCells 4 4) =
      [(-3, 1), (-2, 1), (-1, 2), (0, 5), (1, 6), (2, 6), (3, 6), (4, 5), (5, 2), (6, 1), (7, 1)] := rfl

private theorem dpPoly_3x6 :
    dpPoly (rectBoardCells 3 6) =
      [(-5, 1), (-4, 2), (-3, 3), (-2, 5), (-1, 6), (0, 7), (1, 6), (2, 5), (3, 3), (4, 2), (5, 1)] := rfl

private theorem dpPoly_3x8 :
    dpPoly (rectBoardCells 3 8) =
      [(-7, 1), (-6, 3), (-5, 5), (-4, 9), (-3, 13), (-2, 16), (-1, 19), (0, 21),
       (1, 19), (2, 16), (3, 13), (4, 9), (5, 5), (6, 3), (7, 1)] := rfl

private theorem dpPoly_4x6 :
    dpPoly (rectBoardCells 4 6) =
      [(-5, 1), (-4, 2), (-3, 3), (-2, 7), (-1, 11), (0, 16), (1, 24), (2, 31), (3, 35),
       (4, 35), (5, 34), (6, 29), (7, 20), (8, 14), (9, 10), (10, 5), (11, 2), (12, 1), (13, 1)] := rfl

/-- The 40-square staircase Young board with row lengths `(8, 7, 6, 6, 6, 6, 1)`. -/
def staircase40 : Board := youngBoard [8, 7, 6, 6, 6, 6, 1]

private theorem dpPoly_staircase40 :
    dpPoly (youngBoardCells [8, 7, 6, 6, 6, 6, 1]) =
      [(-1, 1), (0, 1), (1, 2), (2, 5), (3, 8), (4, 11), (5, 16), (6, 23), (7, 29),
       (8, 34), (9, 40), (10, 47), (11, 49), (12, 48), (13, 49), (14, 47), (15, 40),
       (16, 34), (17, 29), (18, 23), (19, 16), (20, 11), (21, 8), (22, 5), (23, 2),
       (24, 1), (25, 1)] := rfl

/-! ## Worked Example 1: The `2 × 3` and `3 × 2` Rectangles -/

theorem rect_2x3_card : Fintype.card (Tiling (rectBoard 2 3)) = 3 := by
  have h := (youngBoard_dp_rankCounts (isYoungBoard_rectBoard 2 3) (rectBoardCells 2 3)
    (strictSorted_rectBoardCells 2 3) (toFinset_rectBoardCells 2 3) (-2) 2
    (by rw [dpPoly_2x3]; decide) (by rw [dpPoly_2x3]; decide)).1
  rw [dpPoly_2x3] at h
  exact h

theorem rect_2x3_upFlipCount : upFlipCount (rectBoard 2 3) = 2 := by
  rw [upFlipCount_eq_computeUpFlipCount (strictSorted_rectBoardCells 2 3) (toFinset_rectBoardCells 2 3)]
  rfl

theorem rect_2x3_rankCountList : rankCountList (rectBoard 2 3) 2 = [1, 1, 1] := by
  have h := (youngBoard_dp_rankCounts (isYoungBoard_rectBoard 2 3) (rectBoardCells 2 3)
    (strictSorted_rectBoardCells 2 3) (toFinset_rectBoardCells 2 3) (-2) 2
    (by rw [dpPoly_2x3]; decide) (by rw [dpPoly_2x3]; decide)).2.2
  rw [dpPoly_2x3] at h
  exact h

theorem rect_2x3_unimodal : IsUnimodal (rankCountList (rectBoard 2 3) 2) := by
  rw [rect_2x3_rankCountList]
  exact isUnimodal_of_peak 1 (by decide) (by decide)

theorem rect_3x2_upFlipCount : upFlipCount (rectBoard 3 2) = 2 := by
  rw [upFlipCount_eq_computeUpFlipCount (strictSorted_rectBoardCells 3 2) (toFinset_rectBoardCells 3 2)]
  rfl

theorem rect_3x2_rankCountList : rankCountList (rectBoard 3 2) 2 = [1, 1, 1] := by
  have h := (youngBoard_dp_rankCounts (isYoungBoard_rectBoard 3 2) (rectBoardCells 3 2)
    (strictSorted_rectBoardCells 3 2) (toFinset_rectBoardCells 3 2) (-1) 2
    (by rw [dpPoly_3x2]; decide) (by rw [dpPoly_3x2]; decide)).2.2
  rw [dpPoly_3x2] at h
  exact h

/-- The rank polynomial `q² + q + 1` of the `3 × 2` (and `2 × 3`) board has no real roots. -/
theorem rect_3x2_no_real_roots : ∀ x : ℝ, x ^ 2 + x + 1 ≠ 0 := by
  intro x
  nlinarith [sq_nonneg (x + 1 / 2)]

/-! ## Worked Example 2: The `3 × 4` Rectangle (`11` Tilings, `14` Up-Flips) -/

theorem rect_3x4_upFlipCount : upFlipCount (rectBoard 3 4) = 14 := by
  rw [upFlipCount_eq_computeUpFlipCount (strictSorted_rectBoardCells 3 4) (toFinset_rectBoardCells 3 4)]
  rfl

theorem rect_3x4_rankCountList :
    rankCountList (rectBoard 3 4) 6 = [1, 1, 2, 3, 2, 1, 1] := by
  have h := (youngBoard_dp_rankCounts (isYoungBoard_rectBoard 3 4) (rectBoardCells 3 4)
    (strictSorted_rectBoardCells 3 4) (toFinset_rectBoardCells 3 4) (-3) 6
    (by rw [dpPoly_3x4]; decide) (by rw [dpPoly_3x4]; decide)).2.2
  rw [dpPoly_3x4] at h
  exact h

/-- `3 × 4` fails log-concavity at `[1, 1, 2]` (`1² < 1 * 2`). -/
theorem rect_3x4_not_logConcave : ¬ IsLogConcave (rankCountList (rectBoard 3 4) 6) := by
  rw [rect_3x4_rankCountList]
  exact not_isLogConcave_of_triple 0 (by decide) (by decide)

/-! ## Worked Example 3: The `4 × 4` Square (`36` Tilings, `70` Up-Flips, Flat Top) -/

theorem rect_4x4_card : Fintype.card (Tiling (rectBoard 4 4)) = 36 := by
  have h := (youngBoard_dp_rankCounts (isYoungBoard_rectBoard 4 4) (rectBoardCells 4 4)
    (strictSorted_rectBoardCells 4 4) (toFinset_rectBoardCells 4 4) (-3) 10
    (by rw [dpPoly_4x4]; decide) (by rw [dpPoly_4x4]; decide)).1
  rw [dpPoly_4x4] at h
  exact h

theorem rect_4x4_upFlipCount : upFlipCount (rectBoard 4 4) = 70 := by
  rw [upFlipCount_eq_computeUpFlipCount (strictSorted_rectBoardCells 4 4) (toFinset_rectBoardCells 4 4)]
  rfl

theorem rect_4x4_rankCountList :
    rankCountList (rectBoard 4 4) 10 = [1, 1, 2, 5, 6, 6, 6, 5, 2, 1, 1] := by
  have h := (youngBoard_dp_rankCounts (isYoungBoard_rectBoard 4 4) (rectBoardCells 4 4)
    (strictSorted_rectBoardCells 4 4) (toFinset_rectBoardCells 4 4) (-3) 10
    (by rw [dpPoly_4x4]; decide) (by rw [dpPoly_4x4]; decide)).2.2
  rw [dpPoly_4x4] at h
  exact h

theorem rect_4x4_symmetric : IsSymmetric (rankCountList (rectBoard 4 4) 10) := by
  rw [rect_4x4_rankCountList]; rfl

theorem rect_4x4_unimodal : IsUnimodal (rankCountList (rectBoard 4 4) 10) := by
  rw [rect_4x4_rankCountList]
  exact isUnimodal_of_peak 5 (by decide) (by decide)

/-- The `4 × 4` board exhibits a three-rank flat top `6, 6, 6` at ranks `4, 5, 6`. -/
theorem rect_4x4_flat_top :
    tilingRankCount (rectBoard 4 4) 4 = 6 ∧
    tilingRankCount (rectBoard 4 4) 5 = 6 ∧
    tilingRankCount (rectBoard 4 4) 6 = 6 := by
  have h := (youngBoard_dp_rankCounts (isYoungBoard_rectBoard 4 4) (rectBoardCells 4 4)
    (strictSorted_rectBoardCells 4 4) (toFinset_rectBoardCells 4 4) (-3) 10
    (by rw [dpPoly_4x4]; decide) (by rw [dpPoly_4x4]; decide)).2.1
  rw [h 4, h 5, h 6, dpPoly_4x4]
  decide

/-! ## Worked Example 4: `3 × 6` and `3 × 8` with Explicit Centred Block Decompositions -/

theorem rect_3x6_upFlipCount : upFlipCount (rectBoard 3 6) = 78 := by
  rw [upFlipCount_eq_computeUpFlipCount (strictSorted_rectBoardCells 3 6) (toFinset_rectBoardCells 3 6)]
  rfl

theorem rect_3x6_rankCountList :
    rankCountList (rectBoard 3 6) 10 = [1, 2, 3, 5, 6, 7, 6, 5, 3, 2, 1] := by
  have h := (youngBoard_dp_rankCounts (isYoungBoard_rectBoard 3 6) (rectBoardCells 3 6)
    (strictSorted_rectBoardCells 3 6) (toFinset_rectBoardCells 3 6) (-5) 10
    (by rw [dpPoly_3x6]; decide) (by rw [dpPoly_3x6]; decide)).2.2
  rw [dpPoly_3x6] at h
  exact h

/-- `3 × 6` fails log-concavity at `[2, 3, 5]` (`3² < 2 * 5`). -/
theorem rect_3x6_not_logConcave : ¬ IsLogConcave (rankCountList (rectBoard 3 6) 10) := by
  rw [rect_3x6_rankCountList]
  exact not_isLogConcave_of_triple 1 (by decide) (by decide)

/-- Explicit centred flat-row stack of `3 × 6` (Figure 2): widths `11, 9, 7, 5, 5, 3, 1`. -/
theorem S_3_block_stack :
    S 3 = blockPoly 5 + blockPoly 4 + blockPoly 3 + 2 * blockPoly 2 + blockPoly 1 + blockPoly 0 := by
  apply LaurentPolynomial.ext
  intro s
  have hcoeff_S3 : (S 3).coeff s = (polyToLPoly (dpPoly (rectBoardCells 3 6))).coeff s := by
    have hmin := (youngBoard_dp_rankCounts (isYoungBoard_rectBoard 3 6) (rectBoardCells 3 6)
      (strictSorted_rectBoardCells 3 6) (toFinset_rectBoardCells 3 6) (-5) 10
      (by rw [dpPoly_3x6]; decide) (by rw [dpPoly_3x6]; decide)).2.1
    by_cases hs : -5 ≤ s ∧ s ≤ 5
    · let r : ℕ := (s + 5).toNat
      have hsr : (r : ℤ) - ((2 * 3 - 1 : ℕ) : ℤ) = s := by omega
      have hsr2 : (-5 : ℤ) + (r : ℤ) = s := by omega
      rw [← hsr, ← tilingRankCount_width3_eq_S_coeff (show 1 ≤ 3 by omega) r, hmin r, hsr2,
        coeff_polyToLPoly, hsr]
    · have hzeroL : (S 3).coeff s = 0 := by
        rw [S, coeff_sum_LPoly]
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [coeff_qPow]
        have hbd := Width3Vec.coordSum_bounds v
        have hne : v.coordSum ≠ s := by omega
        simp [hne]
      have hzeroR : (polyToLPoly (dpPoly (rectBoardCells 3 6))).coeff s = 0 := by
        rw [coeff_polyToLPoly, dpPoly_3x6]
        suffices h : polyCoeff [(-5, 1), (-4, 2), (-3, 3), (-2, 5), (-1, 6), (0, 7),
            (1, 6), (2, 5), (3, 3), (4, 2), (5, 1)] s = 0 by simp [h]
        unfold polyCoeff
        rw [List.sum_eq_zero_iff_forall_eq_nat]
        intro n hn
        rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
        rw [List.mem_filter] at hx
        have hxs : x.1 = s := by simpa using hx.2
        have hxrange : -5 ≤ x.1 ∧ x.1 ≤ 5 := by
          have hall : ∀ y ∈ ([(-5, 1), (-4, 2), (-3, 3), (-2, 5), (-1, 6), (0, 7),
              (1, 6), (2, 5), (3, 3), (4, 2), (5, 1)] : SparsePoly),
              -5 ≤ y.1 ∧ y.1 ≤ 5 := by decide
          exact hall x hx.1
        omega
      rw [hzeroL, hzeroR]
  rw [hcoeff_S3, coeff_polyToLPoly, dpPoly_3x6]
  have hc2 : (2 : LPoly) = ((2 : ℕ) : LPoly) := by norm_num
  rw [hc2]
  simp only [coeff_add_LPoly, coeff_natCast_mul_LPoly, coeff_blockPoly, abs_le]
  by_cases hs : -5 ≤ s ∧ s ≤ 5
  · have hmem : s ∈ ({-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    rcases Finset.mem_insert.mp hmem with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_singleton.mp h with rfl; decide
  · have hL : polyCoeff [(-5, 1), (-4, 2), (-3, 3), (-2, 5), (-1, 6), (0, 7),
        (1, 6), (2, 5), (3, 3), (4, 2), (5, 1)] s = 0 := by
      unfold polyCoeff
      rw [List.sum_eq_zero_iff_forall_eq_nat]
      intro n hn
      rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
      rw [List.mem_filter] at hx
      have hxs : x.1 = s := by simpa using hx.2
      have hxrange : -5 ≤ x.1 ∧ x.1 ≤ 5 := by
        have hall : ∀ y ∈ ([(-5, 1), (-4, 2), (-3, 3), (-2, 5), (-1, 6), (0, 7),
            (1, 6), (2, 5), (3, 3), (4, 2), (5, 1)] : SparsePoly),
            -5 ≤ y.1 ∧ y.1 ≤ 5 := by decide
        exact hall x hx.1
      omega
    rw [hL]
    split_ifs <;> omega

theorem rect_3x8_rankCountList :
    rankCountList (rectBoard 3 8) 14 =
      [1, 3, 5, 9, 13, 16, 19, 21, 19, 16, 13, 9, 5, 3, 1] := by
  have h := (youngBoard_dp_rankCounts (isYoungBoard_rectBoard 3 8) (rectBoardCells 3 8)
    (strictSorted_rectBoardCells 3 8) (toFinset_rectBoardCells 3 8) (-7) 14
    (by rw [dpPoly_3x8]; decide) (by rw [dpPoly_3x8]; decide)).2.2
  rw [dpPoly_3x8] at h
  exact h

/-- `3 × 8` fails log-concavity at `[3, 5, 9]` (`5² < 3 * 9`). -/
theorem rect_3x8_not_logConcave : ¬ IsLogConcave (rankCountList (rectBoard 3 8) 14) := by
  rw [rect_3x8_rankCountList]
  exact not_isLogConcave_of_triple 1 (by decide) (by decide)

/-- Explicit centred flat-row stack of `3 × 8` (Figure 2):
`[15] + 2[13] + 2[11] + 4[9] + 4[7] + 3[5] + 3[3] + 2[1]`. -/
theorem S_4_block_stack :
    S 4 = blockPoly 7 + 2 * blockPoly 6 + 2 * blockPoly 5 + 4 * blockPoly 4 +
      4 * blockPoly 3 + 3 * blockPoly 2 + 3 * blockPoly 1 + 2 * blockPoly 0 := by
  apply LaurentPolynomial.ext
  intro s
  have hcoeff_S4 : (S 4).coeff s = (polyToLPoly (dpPoly (rectBoardCells 3 8))).coeff s := by
    have hmin := (youngBoard_dp_rankCounts (isYoungBoard_rectBoard 3 8) (rectBoardCells 3 8)
      (strictSorted_rectBoardCells 3 8) (toFinset_rectBoardCells 3 8) (-7) 14
      (by rw [dpPoly_3x8]; decide) (by rw [dpPoly_3x8]; decide)).2.1
    by_cases hs : -7 ≤ s ∧ s ≤ 7
    · let r : ℕ := (s + 7).toNat
      have hsr : (r : ℤ) - ((2 * 4 - 1 : ℕ) : ℤ) = s := by omega
      have hsr2 : (-7 : ℤ) + (r : ℤ) = s := by omega
      rw [← hsr, ← tilingRankCount_width3_eq_S_coeff (show 1 ≤ 4 by omega) r, hmin r, hsr2,
        coeff_polyToLPoly, hsr]
    · have hzeroL : (S 4).coeff s = 0 := by
        rw [S, coeff_sum_LPoly]
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [coeff_qPow]
        have hbd := Width3Vec.coordSum_bounds v
        have hne : v.coordSum ≠ s := by omega
        simp [hne]
      have hzeroR : (polyToLPoly (dpPoly (rectBoardCells 3 8))).coeff s = 0 := by
        rw [coeff_polyToLPoly, dpPoly_3x8]
        suffices h : polyCoeff [(-7, 1), (-6, 3), (-5, 5), (-4, 9), (-3, 13), (-2, 16), (-1, 19),
            (0, 21), (1, 19), (2, 16), (3, 13), (4, 9), (5, 5), (6, 3), (7, 1)] s = 0 by simp [h]
        unfold polyCoeff
        rw [List.sum_eq_zero_iff_forall_eq_nat]
        intro n hn
        rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
        rw [List.mem_filter] at hx
        have hxs : x.1 = s := by simpa using hx.2
        have hxrange : -7 ≤ x.1 ∧ x.1 ≤ 7 := by
          have hall : ∀ y ∈ ([(-7, 1), (-6, 3), (-5, 5), (-4, 9), (-3, 13), (-2, 16), (-1, 19),
              (0, 21), (1, 19), (2, 16), (3, 13), (4, 9), (5, 5), (6, 3), (7, 1)] : SparsePoly),
              -7 ≤ y.1 ∧ y.1 ≤ 7 := by decide
          exact hall x hx.1
        omega
      rw [hzeroL, hzeroR]
  rw [hcoeff_S4, coeff_polyToLPoly, dpPoly_3x8]
  have hc2 : (2 : LPoly) = ((2 : ℕ) : LPoly) := by norm_num
  have hc3 : (3 : LPoly) = ((3 : ℕ) : LPoly) := by norm_num
  have hc4 : (4 : LPoly) = ((4 : ℕ) : LPoly) := by norm_num
  rw [hc2, hc3, hc4]
  simp only [coeff_add_LPoly, coeff_natCast_mul_LPoly, coeff_blockPoly, abs_le]
  by_cases hs : -7 ≤ s ∧ s ≤ 7
  · have hmem : s ∈ ({-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    rcases Finset.mem_insert.mp hmem with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_insert.mp h with rfl | h; · decide
    rcases Finset.mem_singleton.mp h with rfl; decide
  · have hL : polyCoeff [(-7, 1), (-6, 3), (-5, 5), (-4, 9), (-3, 13), (-2, 16), (-1, 19),
        (0, 21), (1, 19), (2, 16), (3, 13), (4, 9), (5, 5), (6, 3), (7, 1)] s = 0 := by
      unfold polyCoeff
      rw [List.sum_eq_zero_iff_forall_eq_nat]
      intro n hn
      rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
      rw [List.mem_filter] at hx
      have hxs : x.1 = s := by simpa using hx.2
      have hxrange : -7 ≤ x.1 ∧ x.1 ≤ 7 := by
        have hall : ∀ y ∈ ([(-7, 1), (-6, 3), (-5, 5), (-4, 9), (-3, 13), (-2, 16), (-1, 19),
            (0, 21), (1, 19), (2, 16), (3, 13), (4, 9), (5, 5), (6, 3), (7, 1)] : SparsePoly),
            -7 ≤ y.1 ∧ y.1 ≤ 7 := by decide
        exact hall x hx.1
      omega
    rw [hL]
    split_ifs <;> omega

/-! ## Bonus Width-4 Example: The `4 × 6` Rectangle (Asymmetric Yet Unimodal!) -/

theorem rect_4x6_card : Fintype.card (Tiling (rectBoard 4 6)) = 281 := by
  have h := (youngBoard_dp_rankCounts (isYoungBoard_rectBoard 4 6) (rectBoardCells 4 6)
    (strictSorted_rectBoardCells 4 6) (toFinset_rectBoardCells 4 6) (-5) 18
    (by rw [dpPoly_4x6]; decide) (by rw [dpPoly_4x6]; decide)).1
  rw [dpPoly_4x6] at h
  exact h

theorem rect_4x6_rankCountList :
    rankCountList (rectBoard 4 6) 18 =
      [1, 2, 3, 7, 11, 16, 24, 31, 35, 35, 34, 29, 20, 14, 10, 5, 2, 1, 1] := by
  have h := (youngBoard_dp_rankCounts (isYoungBoard_rectBoard 4 6) (rectBoardCells 4 6)
    (strictSorted_rectBoardCells 4 6) (toFinset_rectBoardCells 4 6) (-5) 18
    (by rw [dpPoly_4x6]; decide) (by rw [dpPoly_4x6]; decide)).2.2
  rw [dpPoly_4x6] at h
  exact h

theorem rect_4x6_unimodal : IsUnimodal (rankCountList (rectBoard 4 6) 18) := by
  rw [rect_4x6_rankCountList]
  exact isUnimodal_of_peak 8 (by decide) (by decide)

/-- The `4 × 6` rectangle is unimodal WITHOUT being rank-symmetric (`r_1 = 2 ≠ 1 = r_{17}`). -/
theorem rect_4x6_not_symmetric : ¬ IsSymmetric (rankCountList (rectBoard 4 6) 18) := by
  rw [rect_4x6_rankCountList, IsSymmetric]
  decide

/-! ## Sharp Counterexample: The 40-Square Staircase Board `(8, 7, 6, 6, 6, 6, 1)` Fails Unimodality -/

theorem staircase40_isYoungBoard : IsYoungBoard staircase40 :=
  isYoungBoard_youngBoard_of_antitone (by decide)

theorem staircase40_card_cells : staircase40.card = 40 := by
  rw [staircase40, ← toFinset_youngBoardCells]
  decide

/-- The 40-square staircase board `(8, 7, 6, 6, 6, 6, 1)` has exactly **580** domino tilings. -/
theorem staircase40_card_tilings : Fintype.card (Tiling staircase40) = 580 := by
  have h := (youngBoard_dp_rankCounts staircase40_isYoungBoard
    (youngBoardCells [8, 7, 6, 6, 6, 6, 1])
    (strictSorted_youngBoardCells [8, 7, 6, 6, 6, 6, 1])
    (toFinset_youngBoardCells [8, 7, 6, 6, 6, 6, 1]) (-1) 26
    (by rw [dpPoly_staircase40]; decide) (by rw [dpPoly_staircase40]; decide)).1
  rw [dpPoly_staircase40] at h
  exact h

/-- Exact flip-rank counts of the 40-square staircase board `(8, 7, 6, 6, 6, 6, 1)`:
`[1, 1, 2, 5, 8, 11, 16, 23, 29, 34, 40, 47, 49, 48, 49, 47, 40, 34, 29, 23, 16, 11, 8, 5, 2, 1, 1]`. -/
theorem staircase40_rankCountList :
    rankCountList staircase40 26 =
      [1, 1, 2, 5, 8, 11, 16, 23, 29, 34, 40, 47, 49, 48, 49, 47, 40, 34, 29, 23, 16, 11, 8, 5, 2, 1, 1] := by
  have h := (youngBoard_dp_rankCounts staircase40_isYoungBoard
    (youngBoardCells [8, 7, 6, 6, 6, 6, 1])
    (strictSorted_youngBoardCells [8, 7, 6, 6, 6, 6, 1])
    (toFinset_youngBoardCells [8, 7, 6, 6, 6, 6, 1]) (-1) 26
    (by rw [dpPoly_staircase40]; decide) (by rw [dpPoly_staircase40]; decide)).2.2
  rw [dpPoly_staircase40] at h
  exact h

/-- Explicit dip at ranks `12, 13, 14` of `staircase40`: `49 > 48 < 49`. -/
theorem staircase40_dip :
    tilingRankCount staircase40 11 = 47 ∧
    tilingRankCount staircase40 12 = 49 ∧
    tilingRankCount staircase40 13 = 48 ∧
    tilingRankCount staircase40 14 = 49 ∧
    tilingRankCount staircase40 15 = 47 := by
  have h := (youngBoard_dp_rankCounts staircase40_isYoungBoard
    (youngBoardCells [8, 7, 6, 6, 6, 6, 1])
    (strictSorted_youngBoardCells [8, 7, 6, 6, 6, 6, 1])
    (toFinset_youngBoardCells [8, 7, 6, 6, 6, 6, 1]) (-1) 26
    (by rw [dpPoly_staircase40]; decide) (by rw [dpPoly_staircase40]; decide)).2.1
  rw [h 11, h 12, h 13, h 14, h 15, dpPoly_staircase40]
  decide

/-- **Sharp Counterexample Theorem (Unconditional)**:
The 40-square staircase Young board `(8, 7, 6, 6, 6, 6, 1)` is NOT rank-unimodal. -/
theorem staircase40_not_unimodal : ¬ IsUnimodal (rankCountList staircase40 26) := by
  rw [staircase40_rankCountList, isUnimodal_iff_no_dip]
  push Not
  exact ⟨12, 13, 14, by decide, by decide, by decide, by decide, by decide⟩

/-- Non-rectangular Young / staircase boards can fail domino flip rank-unimodality. -/
theorem exists_nonunimodal_youngBoard :
    ∃ (parts : List ℕ) (M : ℕ),
      IsYoungBoard (youngBoard parts) ∧
      Nonempty (Tiling (youngBoard parts)) ∧
      ¬ IsUnimodal (rankCountList (youngBoard parts) M) := by
  have hne : Nonempty (Tiling staircase40) := by
    have hc : 0 < Fintype.card (Tiling staircase40) := by rw [staircase40_card_tilings]; omega
    exact Fintype.card_pos_iff.mp hc
  exact ⟨[8, 7, 6, 6, 6, 6, 1], 26, staircase40_isYoungBoard, hne, staircase40_not_unimodal⟩

end DominoFlips
