/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DominoFlips.Board
public import DominoFlips.Thurston
public import DominoFlips.Width3Lattice
public import DominoFlips.GeneratingFunction
public import DominoFlips.UMWords
public import DominoFlips.TransferDP
public import DominoFlips.Examples
public import DominoFlips.SymmetryAndRoots


/-!
# Companion-Paper Headline Alignment Bundles and Sanity Witnesses for `DominoFlips`

Pure-kernel, 100% additive 1-to-1 theorem bundles aligning every proved main result of
the companion paper (`Theorem 1`, `Proposition 2`, `Lemma 3`, `Proposition 4`, and `Proposition 5`)
with the `DominoFlips` library, plus the exact Hasse-diagram cover-relation theorem for
the hexagon-chain poset `HexagonElem k` and five explicit sanity witnesses.

All upstream modules (`Board`, `Thurston`, `Width3Lattice`, `GeneratingFunction`,
`UMWords`, `TransferDP`, `Examples`, `SymmetryAndRoots`) remain untouched.
Zero `sorry`, zero `native_decide`, standard 3 Lean axioms only.
-/

@[expose] public section

namespace DominoFlips

/-! ## Sanity Witnesses (Trust Boundary Box 1 Checks) -/

/-- Bottom-left cell `(0, 0)` is blue under the chessboard parity convention. -/
theorem sanity_isBlue_origin : isBlue 0 0 = true := rfl

/-- Adjacent cell `(0, 1)` is white under the chessboard parity convention. -/
theorem sanity_isBlue_0_1 : isBlue 0 1 = false := rfl

/-- A vertical domino rooted at white cell `(0, 1)` contributes `+1` to `psi`. -/
theorem sanity_vertWeight_0_1 : (Domino.vert 0 1).vertWeight = 1 := rfl

/-- Middle rank count `r_3` of the `3 × 4` rectangle equals `3`. -/
theorem sanity_rect_3x4_rank3 : tilingRankCount (rectBoard 3 4) 3 = 3 := by
  have h := congrArg (fun l => l[3]?) rect_3x4_rankCountList
  simpa [rankCountList] using h

/-- Central dip rank count `r_{13}` of the `40`-square staircase `(8,7,6,6,6,6,1)` equals `48`. -/
theorem sanity_staircase40_rank13 : tilingRankCount staircase40 13 = 48 :=
  staircase40_dip.2.2.1

/-! ## Exact Hasse-Diagram Cover Relations of the Hexagon-Chain Poset `P_k` -/

/-- Exact Hasse-diagram cover characterization of `HexagonElem k` for every `k ≥ 1`:
`x ⋖ y` holds if and only if `(x, y)` is one of:
- a vertical rung `b_p ⋖ t_p` at an even 0-indexed position `p` (1-indexed odd position),
- a lower hexagon edge `b_{2i+1} ⋖ b_{2i}` or `b_{2i+1} ⋖ b_{2i+2}` (0-indexed), or
- an upper hexagon edge `t_{2i} ⋖ t_{2i+1}` or `t_{2i+2} ⋖ t_{2i+1}` (0-indexed).
In particular, for `k ≥ 2`, the Hasse diagram of `P_k` is a chain of `k - 1` hexagons
sharing the vertical rungs at interior even 0-indexed positions (1-indexed odd positions). -/
theorem hexagonElem_covBy_iff {k : ℕ} (_hk : 1 ≤ k) (x y : HexagonElem k) :
    x ⋖ y ↔
      (x.top = false ∧ y.top = true ∧ x.idx = y.idx ∧ x.idx.val % 2 = 0) ∨
      (x.top = false ∧ y.top = false ∧ x.idx.val % 2 = 1 ∧
        (y.idx.val + 1 = x.idx.val ∨ x.idx.val + 1 = y.idx.val)) ∨
      (x.top = true ∧ y.top = true ∧ y.idx.val % 2 = 1 ∧
        (x.idx.val + 1 = y.idx.val ∨ y.idx.val + 1 = x.idx.val)) := by
  have hlt_iff : ∀ a b : HexagonElem k, a < b ↔ hexLe a b ∧ a ≠ b :=
    fun a b => ⟨fun h => ⟨h.le, h.ne⟩, fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne⟩
  constructor
  · intro hcov
    have hle : hexLe x y := hcov.le
    have hne : x ≠ y := hcov.ne
    rcases hle with rfl | h1 | h2 | h3 | h4
    · exact absurd rfl hne
    · rcases h1 with ⟨hx, hy, hidx⟩
      by_cases hpar : x.idx.val % 2 = 0
      · exact Or.inl ⟨hx, hy, hidx, hpar⟩
      · exfalso
        have hlt0 : x.idx.val - 1 < 2 * k - 1 := by omega
        let z : HexagonElem k := ⟨⟨x.idx.val - 1, hlt0⟩, false⟩
        have hxz : x < z := (hlt_iff x z).mpr ⟨Or.inr (Or.inr (Or.inl ⟨hx, rfl, by omega, Or.inl (by dsimp [z]; omega)⟩)),
          fun heq => by have := congrArg (fun a : HexagonElem k => a.idx.val) heq; dsimp [z] at this; omega⟩
        have hzy : z < y := (hlt_iff z y).mpr ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hy, Or.inr (Or.inl ⟨by rw [← hidx]; omega, Or.inl (by dsimp [z]; rw [← hidx]; omega)⟩)⟩))),
          fun heq => by have := congrArg HexagonElem.top heq; dsimp [z] at this; rw [hy] at this; cases this⟩
        exact hcov.2 hxz hzy
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
    · exfalso
      rcases h4 with ⟨hx, hy, hcases⟩
      rcases hcases with ⟨hxodd, hadj⟩ | ⟨hyodd, hadj⟩ | ⟨hxodd, hyodd, hadj⟩
      · let z : HexagonElem k := ⟨y.idx, false⟩
        have hxz : x < z := (hlt_iff x z).mpr ⟨Or.inr (Or.inr (Or.inl ⟨hx, rfl, hxodd, hadj⟩)),
          fun heq => by have := congrArg (fun a : HexagonElem k => a.idx.val) heq; dsimp [z] at this; omega⟩
        have hzy : z < y := (hlt_iff z y).mpr ⟨Or.inr (Or.inl ⟨rfl, hy, rfl⟩),
          fun heq => by have := congrArg HexagonElem.top heq; dsimp [z] at this; rw [hy] at this; cases this⟩
        exact hcov.2 hxz hzy
      · let z : HexagonElem k := ⟨x.idx, true⟩
        have hxz : x < z := (hlt_iff x z).mpr ⟨Or.inr (Or.inl ⟨hx, rfl, rfl⟩),
          fun heq => by have := congrArg HexagonElem.top heq; dsimp [z] at this; rw [hx] at this; cases this⟩
        have hzy : z < y := (hlt_iff z y).mpr ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hy, hyodd, hadj⟩))),
          fun heq => by have := congrArg (fun a : HexagonElem k => a.idx.val) heq; dsimp [z] at this; omega⟩
        exact hcov.2 hxz hzy
      · have hmid_lt : (x.idx.val + y.idx.val) / 2 < 2 * k - 1 := by omega
        let z : HexagonElem k := ⟨⟨(x.idx.val + y.idx.val) / 2, hmid_lt⟩, false⟩
        have hxz : x < z := (hlt_iff x z).mpr ⟨Or.inr (Or.inr (Or.inl ⟨hx, rfl, hxodd, by dsimp [z]; omega⟩)),
          fun heq => by have := congrArg (fun a : HexagonElem k => a.idx.val) heq; dsimp [z] at this; omega⟩
        have hzy : z < y := (hlt_iff z y).mpr ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hy, Or.inr (Or.inl ⟨hyodd, by dsimp [z]; omega⟩)⟩))),
          fun heq => by have := congrArg HexagonElem.top heq; dsimp [z] at this; rw [hy] at this; cases this⟩
        exact hcov.2 hxz hzy
  · rintro (⟨hx, hy, hidx, hpar⟩ | ⟨hx, hy, hxodd, hadj⟩ | ⟨hx, hy, hyodd, hadj⟩)
    · refine ⟨(hlt_iff x y).mpr ⟨Or.inr (Or.inl ⟨hx, hy, hidx⟩),
        fun heq => by have := congrArg HexagonElem.top heq; rw [hx, hy] at this; cases this⟩, ?_⟩
      intro z hxz hzy
      rcases hxz.le with rfl | h1 | h1 | h1 | h1
      · exact hxz.ne rfl
      · have hzeq : z = y := by
          cases z; cases y; simp only [HexagonElem.mk.injEq] at h1 hy ⊢
          exact ⟨h1.2.2.symm.trans hidx, h1.2.1.trans hy.symm⟩
        exact hzy.ne hzeq
      · omega
      · rw [hx] at h1; cases h1.1
      · rcases hzy.le with rfl | h2 | h2 | h2 | h2
        · exact hzy.ne rfl
        · rw [h1.2.1] at h2; cases h2.1
        · rw [h1.2.1] at h2; cases h2.1
        · rw [← hidx] at h2; omega
        · rw [h1.2.1] at h2; cases h2.1
    · refine ⟨(hlt_iff x y).mpr ⟨Or.inr (Or.inr (Or.inl ⟨hx, hy, hxodd, hadj⟩)),
        fun heq => by have := congrArg (fun a : HexagonElem k => a.idx.val) heq; omega⟩, ?_⟩
      intro z hxz hzy
      rcases hxz.le with rfl | h1 | h1 | h1 | h1
      · exact hxz.ne rfl
      · rcases hzy.le with rfl | h2 | h2 | h2 | h2
        · exact hzy.ne rfl
        · rw [h1.2.1] at h2; cases h2.1
        · rw [h1.2.1] at h2; cases h2.1
        · rw [hy] at h2; cases h2.2.1
        · rw [h1.2.1] at h2; cases h2.1
      · rcases hzy.le with rfl | h2 | h2 | h2 | h2
        · exact hzy.ne rfl
        · rw [hy] at h2; cases h2.2.1
        · omega
        · rw [h1.2.1] at h2; cases h2.1
        · rw [hy] at h2; cases h2.2.1
      · rw [hx] at h1; cases h1.1
      · rcases hzy.le with rfl | h2 | h2 | h2 | h2
        · exact hzy.ne rfl
        · rw [h1.2.1] at h2; cases h2.1
        · rw [h1.2.1] at h2; cases h2.1
        · rw [hy] at h2; cases h2.2.1
        · rw [h1.2.1] at h2; cases h2.1
    · refine ⟨(hlt_iff x y).mpr ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy, hyodd, hadj⟩))),
        fun heq => by have := congrArg (fun a : HexagonElem k => a.idx.val) heq; omega⟩, ?_⟩
      intro z hxz hzy
      rcases hxz.le with rfl | h1 | h1 | h1 | h1
      · exact hxz.ne rfl
      · rw [hx] at h1; cases h1.1
      · rw [hx] at h1; cases h1.1
      · rcases hzy.le with rfl | h2 | h2 | h2 | h2
        · exact hzy.ne rfl
        · rw [h1.2.1] at h2; cases h2.1
        · rw [h1.2.1] at h2; cases h2.1
        · omega
        · rw [h1.2.1] at h2; cases h2.1
      · rw [hx] at h1; cases h1.1

/-! ## Companion-Paper Headline Alignment Theorems (5 of 5 Main Proved Results) -/

/-- **Theorem 1 (Width-3 Rank Symmetry and Unimodality)**:
For every integer `k ≥ 1`, the flip-rank counts `r_0, ..., r_{4k - 2}` of `L(3, 2k)` satisfy
`r_i = 0` for `i > 4k - 2`, symmetry `r_i = r_{4k - 2 - i}`, unimodality peaking at `2k - 1`,
and the centered flat-row decomposition
`S_k(q) = q^{-(2k-1)} ∑_{i=0}^{4k-2} r_i q^i = ∑_{j=0}^{2k-1} F_{k,j}[2j+1]`
with nonnegative integer multiplicities `F_{k,j} = 1_{j=1} + ∑_{i=2}^k f_{i,j}`.
Every tileable width-3 rectangle (both `3 × n` and `m × 3`, i.e., `3 × 2k` and `2k × 3`) is
rank-symmetric and rank-unimodal, while odd-length `3 × (2k + 1)` boards admit no tilings. -/
theorem paper_thm1_width3_main :
    (∀ k : ℕ, 1 ≤ k →
      (∀ r > 4 * k - 2, tilingRankCount (rectBoard 3 (2 * k)) r = 0) ∧
      (∀ i ≤ 4 * k - 2,
        tilingRankCount (rectBoard 3 (2 * k)) i =
          tilingRankCount (rectBoard 3 (2 * k)) (4 * k - 2 - i)) ∧
      (∀ i j, i ≤ j → j ≤ 2 * k - 1 →
        tilingRankCount (rectBoard 3 (2 * k)) i ≤ tilingRankCount (rectBoard 3 (2 * k)) j) ∧
      (∀ i j, 2 * k - 1 ≤ i → i ≤ j → j ≤ 4 * k - 2 →
        tilingRankCount (rectBoard 3 (2 * k)) j ≤ tilingRankCount (rectBoard 3 (2 * k)) i) ∧
      IsSymmetric (rankCountList (rectBoard 3 (2 * k)) (4 * k - 2)) ∧
      IsUnimodal (rankCountList (rectBoard 3 (2 * k)) (4 * k - 2)) ∧
      S k = qPow (-((2 * k - 1 : ℕ) : ℤ)) *
        ∑ i ∈ Finset.range (4 * k - 1),
          (tilingRankCount (rectBoard 3 (2 * k)) i : LPoly) * qPow (i : ℤ) ∧
      S k = ∑ j ∈ Finset.range (2 * k), (width3BlockMult k j : LPoly) * blockPoly j ∧
      IsSymmetric (rankCountList (rectBoard (2 * k) 3) (4 * k - 2)) ∧
      IsUnimodal (rankCountList (rectBoard (2 * k) 3) (4 * k - 2))) ∧
    (∀ n : ℕ, 1 ≤ n → Even (3 * n) →
      ∃ M : ℕ, (∀ r > M, tilingRankCount (rectBoard 3 n) r = 0) ∧
        IsSymmetric (rankCountList (rectBoard 3 n) M) ∧
        IsUnimodal (rankCountList (rectBoard 3 n) M)) ∧
    (∀ m : ℕ, 1 ≤ m → Even (m * 3) →
      ∃ M : ℕ, (∀ r > M, tilingRankCount (rectBoard m 3) r = 0) ∧
        IsSymmetric (rankCountList (rectBoard m 3) M) ∧
        IsUnimodal (rankCountList (rectBoard m 3) M)) ∧
    (∀ k : ℕ, IsEmpty (Tiling (rectBoard 3 (2 * k + 1)))) := by
  refine ⟨?_, ?_, width3_transposed_conjecture_holds, rectBoard_3_odd_isEmpty⟩
  · intro k hk
    have hsu := width3_rank_symm_and_unimodal hk
    exact ⟨fun r hr => tilingRankCount_width3_eq_zero_of_gt hk hr,
      hsu.1, hsu.2.1, hsu.2.2,
      width3_rank_symmetric hk, width3_rank_unimodal hk,
      S_eq_centered_rankPoly hk, width3_block_decomp hk,
      width3_transposed_rank_symmetric hk, width3_transposed_rank_unimodal hk⟩
  · intro n hn heven
    have hn_even : Even n := by
      rcases heven with ⟨t, ht⟩
      exact ⟨n / 2, by omega⟩
    rcases hn_even with ⟨k, rfl⟩
    have h2k : k + k = 2 * k := by omega
    rw [h2k] at hn ⊢
    have hk : 1 ≤ k := by omega
    exact ⟨4 * k - 2, fun r hr => tilingRankCount_width3_eq_zero_of_gt hk hr,
      width3_rank_symmetric hk, width3_rank_unimodal hk⟩

/-- **Proposition 2 (Slice Lattice `L_k`, Exact Generating Function, and Hexagon Poset `P_k`)**:
1. For every `k ≥ 1`, `tilingToVec` is a bijection `L(3, 2k) ≃ L_k` under which upward flips
   correspond to single-coordinate unit increases (`UnitStepUp`), upward-flip reachability
   matches the coordinate distributive-lattice order `≤`, cover relations in `L_k` coincide
   with `UnitStepUp`, and the rank of `T` equals `(2k - 1) + (tilingToVec T).coordSum`.
2. With `S 0 = 1` and `D (k + 1) = S (k + 1) - S k`: the cleared-denominator formal power series
   identity `(1 - x)(1 - c x + x^2) ∑ S_k x^k = (1 - q^2 x)(1 - q^{-2} x)` holds in `LPoly[[x]]`,
   `D (k + 1) = u V_k(c)`, `S (k + 3) = [5](S (k + 2) - S (k + 1)) + S k`,
   `D 1 = u`, `D 2 = u c`, `D (k + 2) = c D (k + 1) - D k` (`k ≥ 1`),
   `S k = (1, 1, 1) T^k (1, 0, 0)^T` with `charpoly T = (t - 1)(t^2 - c t + 1)`, and total
   tiling counts obey the OEIS `A001835` recurrence.
3. For every `k ≥ 1`, `L_k ≃o J(P_k)` (`vecToHexIdeal` order-isomorphism onto the distributive
   lattice `HexOrderIdeal k`), `|P_k| = 4k - 2`, `|I(v)| = (2k - 1) + v.coordSum`, and the
   Hasse diagram of `P_k` has the exact hexagon-chain cover relations of `hexagonElem_covBy_iff`. -/
theorem paper_prop2_slice_lattice :
    (∀ k : ℕ, 1 ≤ k →
      Function.Bijective (tilingToVec (k := k)) ∧
      (∀ T₁ T₂ : Tiling (rectBoard 3 (2 * k)),
        UpFlip (rectBoard 3 (2 * k)) T₁ T₂ ↔
          Width3Vec.UnitStepUp (tilingToVec T₁) (tilingToVec T₂)) ∧
      (∀ T₁ T₂ : Tiling (rectBoard 3 (2 * k)),
        (∃ n : ℕ, UpFlipPath (rectBoard 3 (2 * k)) n T₁ T₂) ↔
          tilingToVec T₁ ≤ tilingToVec T₂) ∧
      (∀ v w : Width3Vec k, v ⋖ w ↔ Width3Vec.UnitStepUp v w) ∧
      (∀ T : Tiling (rectBoard 3 (2 * k)),
        IsMinimalTiling (rectBoard 3 (2 * k)) (vecToTiling (Width3Vec.botVec k)) ∧
        UpFlipPath (rectBoard 3 (2 * k)) (((2 * k - 1 : ℕ) : ℤ) + (tilingToVec T).coordSum).toNat
          (vecToTiling (Width3Vec.botVec k)) T ∧
        T.psi = (tilingToVec T).coordSum) ∧
      (∀ r : ℕ, tilingRankCount (rectBoard 3 (2 * k)) r =
        (Finset.univ.filter fun v : Width3Vec k =>
          v.coordSum = (r : ℤ) - ((2 * k - 1 : ℕ) : ℤ)).card)) ∧
    (S 0 = 1 ∧
      (∀ k : ℕ, D (k + 1) = S (k + 1) - S k) ∧
      (1 - PowerSeries.X) * (1 - PowerSeries.C cPoly * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.mk S =
        (1 - PowerSeries.C (qPow 2) * PowerSeries.X) *
          (1 - PowerSeries.C (qPow (-2)) * PowerSeries.X) ∧
      (∀ k : ℕ, D (k + 1) = uPoly * V k) ∧
      (∀ k : ℕ, S (k + 3) = blockPoly 2 * (S (k + 2) - S (k + 1)) + S k) ∧
      D 1 = uPoly ∧
      D 2 = uPoly * cPoly ∧
      (∀ k : ℕ, 1 ≤ k → D (k + 2) = cPoly * D (k + 1) - D k) ∧
      (∀ k : ℕ, S k = ∑ i : Fin 3, ((Tmat ^ k).mulVec ![1, 0, 0]) i) ∧
      Tmat.charpoly =
        (Polynomial.X - 1) * (Polynomial.X ^ 2 - Polynomial.C cPoly * Polynomial.X + 1) ∧
      (∀ k : ℕ, 1 ≤ k →
        Fintype.card (Tiling (rectBoard 3 (2 * (k + 2)))) +
          Fintype.card (Tiling (rectBoard 3 (2 * k))) =
        4 * Fintype.card (Tiling (rectBoard 3 (2 * (k + 1)))))) ∧
    (∀ k : ℕ, 1 ≤ k →
      Fintype.card (HexagonElem k) = 4 * k - 2 ∧
      Function.Bijective (vecToHexIdeal (k := k)) ∧
      (∀ v w : Width3Vec k, vecToHexIdeal v ≤ vecToHexIdeal w ↔ v ≤ w) ∧
      (∀ v : Width3Vec k,
        ((vecToHexIdeal v).elems.card : ℤ) = ((2 * k - 1 : ℕ) : ℤ) + v.coordSum) ∧
      (∀ x y : HexagonElem k, x ⋖ y ↔
        (x.top = false ∧ y.top = true ∧ x.idx = y.idx ∧ x.idx.val % 2 = 0) ∨
        (x.top = false ∧ y.top = false ∧ x.idx.val % 2 = 1 ∧
          (y.idx.val + 1 = x.idx.val ∨ x.idx.val + 1 = y.idx.val)) ∨
        (x.top = true ∧ y.top = true ∧ y.idx.val % 2 = 1 ∧
          (x.idx.val + 1 = y.idx.val ∨ y.idx.val + 1 = x.idx.val)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    exact ⟨(tilingEquivWidth3Vec k).bijective,
      fun T₁ T₂ => upFlip_iff_unitStepUp T₁ T₂,
      fun T₁ T₂ => width3_reachable_iff_le hk T₁ T₂,
      fun v w => Width3Vec.covBy_iff_unitStepUp hk,
      fun T =>
        let h := width3_rank_and_weights hk T
        ⟨h.1, h.2.1, h.2.2.2.1⟩,
      fun r => tilingRankCount_width3_eq_card hk r⟩
  · exact ⟨rfl, fun _ => rfl, S_powerSeries_identity, D_eq_uPoly_mul_V, S_recurrence,
      D_one, D_two, fun _ hk => D_recurrence hk, S_eq_Tmat_pow, charpoly_Tmat,
      fun _ hk => card_tiling_width3_recurrence hk⟩
  · intro k hk
    exact ⟨card_hexagonElem_of_pos hk,
      (width3VecOrderIsoHexIdeal k).bijective,
      fun v w => (width3VecOrderIsoHexIdeal k).map_rel_iff,
      fun v => card_vecToHexIdeal v,
      fun x y => hexagonElem_covBy_iff hk x y⟩

/-- **Lemma 3 (Admissible UM-Word Model, Reflection Involution, and Strict Positivity)**:
1. For every `k ≥ 1`, `D_k(q) = ∑_{y ∈ W_k} q^{H_{2k-1}(y)}` via signed path-matching cancellation.
2. For every `k ≥ 2`, `D_k` is symmetric, event-free admissible words stay at nonnegative prefix
   heights and are characterized by all five clauses of `SatisfiesCond14`, `(D k).coeff j - (D k).coeff (j + 1) = eventFreeCount k j`,
   and `D k = ∑_{j=0}^{2k-1} f_{k,j} [2j+1]`.
3. Step monotonicity `f_{k,j} ≤ f_{k+1, j+2}` (`k ≥ 2`), strict positivity `f_{k,j} > 0`, and
   strict coefficient descent `(D k).coeff (j + 1) < (D k).coeff j` hold for `k = 4` and every
   `k ≥ 6` (`0 ≤ j < 2k`). -/
theorem paper_lem3_um_involution :
    (∀ k : ℕ, 1 ≤ k →
      D k = ∑ y ∈ (Finset.univ : Finset (UMWord k)).filter StepWord.Admissible, qPow y.endHeight) ∧
    (∀ k : ℕ, 2 ≤ k →
      IsSymmLP (D k) ∧
      (∀ j : ℕ, (D k).coeff (j : ℤ) - (D k).coeff ((j + 1 : ℕ) : ℤ) = (eventFreeCount k j : ℤ)) ∧
      D k = ∑ j ∈ Finset.range (2 * k), (eventFreeCount k j : LPoly) * blockPoly j) ∧
    (∀ (k' : ℕ) (y : StepWord (2 * k' + 3)),
      ((y.Admissible ∧ y.EventFree) → ∀ r ≤ 2 * k' + 3, 0 ≤ y.prefixHeight r) ∧
      ((y.Admissible ∧ y.EventFree) ↔ y.SatisfiesCond14)) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ j : ℕ, eventFreeCount k j ≤ eventFreeCount (k + 1) (j + 2)) ∧
    (∀ k : ℕ, (k = 4 ∨ 6 ≤ k) → ∀ j : ℕ, j < 2 * k →
      0 < eventFreeCount k j ∧ (D k).coeff ((j + 1 : ℕ) : ℤ) < (D k).coeff (j : ℤ)) :=
  ⟨fun _ hk => D_eq_admissible_umwords hk,
   fun k hk => ⟨D_symm k, fun j => D_diff_eq_eventFree hk j, D_block_decomp hk⟩,
   fun _ y => ⟨fun ⟨ha, he⟩ => prefixHeight_nonneg_of_eventFree y ha he, eventFree_iff_conditions y⟩,
   fun _ hk j => eventFreeCount_le_succ hk j,
   fun _ hk _ hj => ⟨eventFreeCount_pos hk hj, D_strictly_decreasing hk hj⟩⟩

/-- **Proposition 4 (Forced Palindromy and Structural Proof Obstructions)**:
1. For every tileable rectangle `m × n` (`Even (m * n)`), if `m` is odd, `n` is odd, or `m = n`,
   then `L(m, n)` admits a flip-reversing anti-automorphism and its rank sequence is palindromic.
2. For width `3`, the rank sequence of `3 × 2k` fails log-concavity for `k ∈ {2, 3, 4}` and its
   real rank generating polynomial fails real-rootedness (`Polynomial.Splits` over `ℝ`) for
   `k ∈ {1, 2, 3, 4}`: via proved Rolle's theorem and Newton's inequality (`logConcave_of_splits_real`)
   for `k ∈ {2, 3, 4}`, and directly from the non-real-rooted quadratic `X^2 + X + 1` for `k = 1`
   (whose rank list `[1, 1, 1]` is log-concave).
3. No `3 × 3` matrix `M` over `LPoly` with block-nonnegative entries can have trace `[5]` and
   principal `2 × 2` minor sum `[5]` (in particular, characteristic polynomial
   `(t - 1)(t^2 - c t + 1)`). -/
theorem paper_prop4_rect_sym_failures :
    (∀ m n : ℕ, Even (m * n) → (Odd m ∨ Odd n ∨ m = n) →
      (∃ σ : Tiling (rectBoard m n) ≃ Tiling (rectBoard m n),
        ∀ T₁ T₂, UpFlip (rectBoard m n) (σ T₂) (σ T₁) ↔ UpFlip (rectBoard m n) T₁ T₂) ∧
      (∃ R : ℕ,
        (∀ k > R, tilingRankCount (rectBoard m n) k = 0) ∧
        tilingRankCount (rectBoard m n) R = 1 ∧
        (∀ k ≤ R, tilingRankCount (rectBoard m n) k = tilingRankCount (rectBoard m n) (R - k)) ∧
        IsSymmetric (rankCountList (rectBoard m n) R))) ∧
    ((∀ k ∈ ({2, 3, 4} : Finset ℕ),
      ¬ IsLogConcave (rankCountList (rectBoard 3 (2 * k)) (4 * k - 2))) ∧
     (∀ k ∈ ({1, 2, 3, 4} : Finset ℕ),
      ¬ (rankPolyReal (rectBoard 3 (2 * k)) (4 * k - 2)).Splits)) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) LPoly,
      (∀ i j, IsBlockNonneg (M i j)) →
      Matrix.trace M = blockPoly 2 →
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) +
      (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
      (M 1 1 * M 2 2 - M 1 2 * M 2 1) = blockPoly 2 → False) :=
  ⟨fun _ _ heven hcond => rectBoard_selfDual_and_palindromic heven hcond,
   width3_small_failures,
   no_blockNonneg_3x3_matrix⟩

/-- **Proposition 5 (Universal Young-Board Grading, Worked Boards, and Sharp 40-Square Staircase Dip)**:
1. Every tileable Young diagram `B` has a unique minimal tiling `T₀`, every tiling is reachable
   from `T₀` by a unique-length upward flip path of length `T.psi - T₀.psi`, and rank counts
   match `psi`-level cardinalities.
2. Exact pure-kernel verification of the worked rectangular boards `2 × 3`, `3 × 2`, `3 × 4`,
   `4 × 4` (with three-rank flat top `6, 6, 6`), `3 × 6` and `3 × 8` (with explicit centered
   flat-row stacks `S_3` and `S_4`), and `4 × 6` (unimodal yet asymmetric).
3. The `40`-square staircase Young diagram `(8, 7, 6, 6, 6, 6, 1)` (`staircase40`) has `580`
   tilings, top rank `26`, exact rank counts with central dip `49, 48, 49` at ranks `12, 13, 14`,
   and is unconditionally non-unimodal (`¬ IsUnimodal`). -/
theorem paper_prop5_worked_and_staircase :
    (∀ B : Board, IsYoungBoard B → Nonempty (Tiling B) →
      ∃ T₀ : Tiling B,
        IsMinimalTiling B T₀ ∧
        (∀ T : Tiling B, IsMinimalTiling B T ↔ T = T₀) ∧
        (∀ T : Tiling B, ∃! n : ℕ, UpFlipPath B n T₀ T) ∧
        (∀ T : Tiling B, UpFlipPath B (T.psi - T₀.psi).toNat T₀ T ∧ T₀.psi ≤ T.psi) ∧
        (∀ k : ℕ, tilingRankCount B k =
          (Finset.univ.filter fun T : Tiling B => T.psi = T₀.psi + (k : ℤ)).card)) ∧
    (Fintype.card (Tiling (rectBoard 2 3)) = 3 ∧
      upFlipCount (rectBoard 2 3) = 2 ∧
      rankCountList (rectBoard 2 3) 2 = [1, 1, 1] ∧
      IsUnimodal (rankCountList (rectBoard 2 3) 2) ∧
      Fintype.card (Tiling (rectBoard 3 2)) = 3 ∧
      upFlipCount (rectBoard 3 2) = 2 ∧
      rankCountList (rectBoard 3 2) 2 = [1, 1, 1] ∧
      Fintype.card (Tiling (rectBoard 3 4)) = 11 ∧
      upFlipCount (rectBoard 3 4) = 14 ∧
      rankCountList (rectBoard 3 4) 6 = [1, 1, 2, 3, 2, 1, 1] ∧
      Fintype.card (Tiling (rectBoard 4 4)) = 36 ∧
      upFlipCount (rectBoard 4 4) = 70 ∧
      rankCountList (rectBoard 4 4) 10 = [1, 1, 2, 5, 6, 6, 6, 5, 2, 1, 1] ∧
      IsSymmetric (rankCountList (rectBoard 4 4) 10) ∧
      IsUnimodal (rankCountList (rectBoard 4 4) 10) ∧
      (tilingRankCount (rectBoard 4 4) 4 = 6 ∧
        tilingRankCount (rectBoard 4 4) 5 = 6 ∧
        tilingRankCount (rectBoard 4 4) 6 = 6) ∧
      Fintype.card (Tiling (rectBoard 3 6)) = 41 ∧
      upFlipCount (rectBoard 3 6) = 78 ∧
      rankCountList (rectBoard 3 6) 10 = [1, 2, 3, 5, 6, 7, 6, 5, 3, 2, 1] ∧
      S 3 = blockPoly 5 + blockPoly 4 + blockPoly 3 + 2 * blockPoly 2 + blockPoly 1 + blockPoly 0 ∧
      Fintype.card (Tiling (rectBoard 3 8)) = 153 ∧
      rankCountList (rectBoard 3 8) 14 =
        [1, 3, 5, 9, 13, 16, 19, 21, 19, 16, 13, 9, 5, 3, 1] ∧
      S 4 = blockPoly 7 + 2 * blockPoly 6 + 2 * blockPoly 5 + 4 * blockPoly 4 +
        4 * blockPoly 3 + 3 * blockPoly 2 + 3 * blockPoly 1 + 2 * blockPoly 0 ∧
      Fintype.card (Tiling (rectBoard 4 6)) = 281 ∧
      rankCountList (rectBoard 4 6) 18 =
        [1, 2, 3, 7, 11, 16, 24, 31, 35, 35, 34, 29, 20, 14, 10, 5, 2, 1, 1] ∧
      IsUnimodal (rankCountList (rectBoard 4 6) 18) ∧
      ¬ IsSymmetric (rankCountList (rectBoard 4 6) 18)) ∧
    (IsYoungBoard staircase40 ∧
      staircase40.card = 40 ∧
      Fintype.card (Tiling staircase40) = 580 ∧
      rankCountList staircase40 26 =
        [1, 1, 2, 5, 8, 11, 16, 23, 29, 34, 40, 47, 49, 48, 49, 47, 40, 34, 29, 23, 16, 11, 8, 5, 2, 1, 1] ∧
      (tilingRankCount staircase40 11 = 47 ∧
        tilingRankCount staircase40 12 = 49 ∧
        tilingRankCount staircase40 13 = 48 ∧
        tilingRankCount staircase40 14 = 49 ∧
        tilingRankCount staircase40 15 = 47) ∧
      ¬ IsUnimodal (rankCountList staircase40 26)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hY hne
    rcases young_unique_minimal_and_graded hY hne with ⟨T₀, hmin, huniq, hpath, hpsi⟩
    exact ⟨T₀, hmin, huniq, hpath, hpsi, fun k => tilingRankCount_eq_card_psi hY hmin k⟩
  · exact ⟨rect_2x3_card, rect_2x3_upFlipCount, rect_2x3_rankCountList, rect_2x3_unimodal,
      card_tiling_3x2, rect_3x2_upFlipCount, rect_3x2_rankCountList,
      card_tiling_3x4, rect_3x4_upFlipCount, rect_3x4_rankCountList,
      rect_4x4_card, rect_4x4_upFlipCount, rect_4x4_rankCountList,
      rect_4x4_symmetric, rect_4x4_unimodal, rect_4x4_flat_top,
      card_tiling_3x6, rect_3x6_upFlipCount, rect_3x6_rankCountList, S_3_block_stack,
      card_tiling_3x8, rect_3x8_rankCountList, S_4_block_stack,
      rect_4x6_card, rect_4x6_rankCountList, rect_4x6_unimodal, rect_4x6_not_symmetric⟩
  · exact ⟨staircase40_isYoungBoard, staircase40_card_cells, staircase40_card_tilings,
      staircase40_rankCountList, staircase40_dip, staircase40_not_unimodal⟩

end DominoFlips
