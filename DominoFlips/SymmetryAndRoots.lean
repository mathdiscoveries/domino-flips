/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DominoFlips.Examples
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Positivity

/-!
# Forced Palindromy, Newton's Inequality & Non-Real-Rootedness, and Lattice / Characteristic Polynomial Completeness

Completes the 100% unconditional pure-kernel formalization of all proved claims in
the companion paper:

1. **Proposition 4(1) — Forced Self-Duality and Palindromy (`rectBoard_selfDual_and_palindromic`)**:
   For every tileable rectangle `m × n` (`Even (m * n)`), we prove existence of a tiling,
   existence of a unique maximal tiling `T_top` and exact top rank `R`, unconditional
   transpose rank reversal, and flip-reversing involutions for `Odd m` (vertical reflection),
   `Odd n` (horizontal reflection), and `m = n` (diagonal transposition), yielding both
   self-duality of `L(m, n)` and palindromy `r_k = r_{R - k}`.
2. **Proposition 4(2) — Newton's Inequality and Failure of Real-Rootedness (`width3_small_failures`)**:
   Proves Rolle's theorem for splitting polynomials over `ℝ` (`splits_derivative_real`),
   splitting preservation under reversal (`splits_reverse_real`), Newton's inequality
   (`newton_ineq_of_splits_real`), log-concavity of real-rooted nonnegative polynomials
   (`logConcave_of_splits_real`), and deduces unconditionally that the rank polynomial of
   `3 × 2k` fails real-rootedness for every `k ∈ {1, 2, 3, 4}` and fails log-concavity for
   every `k ∈ {2, 3, 4}`.
3. **Proposition 2 & Theorem 1 Completeness**:
   - Exact characteristic polynomial `Tmat.charpoly = (X - 1) * (X^2 - C cPoly * X + 1)`.
   - Exact cardinality `Fintype.card (HexagonElem k) = 4 * k - 2` (`k ≥ 1`) and distributive
     lattice structure on `HexOrderIdeal k` (`J(P_k)`) plus reachability order equivalence
     `L(3, 2k) ≅ L_k ≅ J(P_k)`.
   - Explicit shifted rank-polynomial formula `S k = q^{-(2k-1)} ∑_{i=0}^{4k-2} r_i q^i` and
     transposed width-3 conjecture theorem `width3_transposed_conjecture_holds`.
-/

@[expose] public section

namespace DominoFlips

/-! ## Part 1: Tileability, Unique Maximal Tiling, and Forced Palindromy (Proposition 4(1)) -/

/-- Horizontal-strip tiling of an `m × (2 * k)` rectangle. -/
def rectBoardHorizTiling (m k : ℕ) : Tiling (rectBoard m (2 * k)) where
  doms := (Finset.range m ×ˢ Finset.range k).image (fun p => Domino.horiz p.1 (2 * p.2))
  subset_board := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨⟨r, j⟩, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    intro ⟨x, y⟩ hq
    rw [Domino.mem_cells_horiz] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [mem_rectBoard] <;> omega
  pairwise_disjoint := by
    intro d₁ hd₁ d₂ hd₂ hne
    simp only [Finset.mem_coe, Finset.mem_image] at hd₁ hd₂
    rcases hd₁ with ⟨⟨r₁, j₁⟩, _, rfl⟩
    rcases hd₂ with ⟨⟨r₂, j₂⟩, _, rfl⟩
    rw [Function.onFun, Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    rw [Domino.mem_cells_horiz] at h1 h2
    have hEq : r₁ = r₂ ∧ j₁ = j₂ := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    exact hne (by rw [hEq.1, hEq.2])
  biUnion_eq := by
    ext ⟨r, c⟩
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      mem_rectBoard]
    constructor
    · rintro ⟨_, ⟨⟨r₀, j₀⟩, ⟨hr₀, hj₀⟩, rfl⟩, hq⟩
      rw [Domino.mem_cells_horiz] at hq
      rcases hq with hq | hq <;> omega
    · rintro ⟨hr, hc⟩
      refine ⟨Domino.horiz r (2 * (c / 2)), ⟨(r, c / 2), ⟨hr, by omega⟩, rfl⟩, ?_⟩
      rw [Domino.mem_cells_horiz]
      by_cases hpar : c % 2 = 0
      · left; exact ⟨rfl, by omega⟩
      · right; exact ⟨rfl, by omega⟩

/-- Every `m × n` rectangle with `Even (m * n)` admits a domino tiling. -/
theorem rectBoard_tileable_of_even {m n : ℕ} (heven : Even (m * n)) :
    Nonempty (Tiling (rectBoard m n)) := by
  rcases Nat.even_mul.mp heven with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k]
    exact ⟨(rectBoardHorizTiling n k).transpose⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k]
    exact ⟨rectBoardHorizTiling m k⟩

/-- A tiling is maximal if no upward `2 × 2` flip is available from it. -/
def IsMaximalTiling (B : Board) (T : Tiling B) : Prop :=
  ∀ T' : Tiling B, ¬ UpFlip B T T'

/-- **Unique Minimal, Unique Maximal, and Top-Rank Theorem for Tileable Rectangles**:
Every tileable rectangle `rectBoard m n` has a unique minimal tiling `T₀`, a unique maximal
tiling `Ttop`, and a unique top rank `R = (Ttop.psi - T₀.psi).toNat` such that every tiling
lies on an upward flip chain `T₀ → ... → T → ... → Ttop` of total length `R`. -/
theorem rectBoard_unique_min_max_and_topRank {m n : ℕ}
    (hne : Nonempty (Tiling (rectBoard m n))) :
    ∃ (T₀ Ttop : Tiling (rectBoard m n)) (R : ℕ),
      (∀ T, IsMinimalTiling (rectBoard m n) T ↔ T = T₀) ∧
      (∀ T, IsMaximalTiling (rectBoard m n) T ↔ T = Ttop) ∧
      UpFlipPath (rectBoard m n) R T₀ Ttop ∧
      (∀ T, UpFlipPath (rectBoard m n) (T.psi - T₀.psi).toNat T₀ T ∧ T₀.psi ≤ T.psi) ∧
      (∀ T, UpFlipPath (rectBoard m n) (Ttop.psi - T.psi).toNat T Ttop ∧ T.psi ≤ Ttop.psi) ∧
      (∀ k > R, tilingRankCount (rectBoard m n) k = 0) ∧
      tilingRankCount (rectBoard m n) R = 1 := by
  rcases young_unique_minimal_and_graded (isYoungBoard_rectBoard m n) hne with
    ⟨T₀, hT₀min, huniq_min, _, hfrom⟩
  have hne_nm : Nonempty (Tiling (rectBoard n m)) := ⟨hne.some.transpose⟩
  rcases young_unique_minimal_and_graded (isYoungBoard_rectBoard n m) hne_nm with
    ⟨S₀, hS₀min, huniq_nm, _, hfrom_nm⟩
  let Ttop : Tiling (rectBoard m n) := S₀.transpose
  have huniq_max : ∀ T : Tiling (rectBoard m n), IsMaximalTiling (rectBoard m n) T ↔ T = Ttop := by
    intro T
    constructor
    · intro hmax
      have hmin_tr : IsMinimalTiling (rectBoard n m) T.transpose := by
        intro S hup
        have hup' : UpFlip (rectBoard m n) T S.transpose := by
          have h1 : UpFlip (rectBoard n m) S.transpose.transpose T.transpose := by
            rw [Tiling.transpose_transpose]; exact hup
          exact upFlip_transpose_iff.mp h1
        exact hmax S.transpose hup'
      have hEq : T.transpose = S₀ := (huniq_nm T.transpose).mp hmin_tr
      calc
        T = T.transpose.transpose := (Tiling.transpose_transpose T).symm
        _ = Ttop := congrArg Tiling.transpose hEq
    · rintro rfl T' hup
      have hup_tr : UpFlip (rectBoard n m) T'.transpose S₀ := by
        simpa [Ttop, Tiling.transpose_transpose] using upFlip_transpose_iff.mpr hup
      exact hS₀min T'.transpose hup_tr
  have hto : ∀ T : Tiling (rectBoard m n),
      UpFlipPath (rectBoard m n) (Ttop.psi - T.psi).toNat T Ttop ∧ T.psi ≤ Ttop.psi := by
    intro T
    rcases hfrom_nm T.transpose with ⟨hpath_nm, _⟩
    have hpath_mn : UpFlipPath (rectBoard m n) (T.transpose.psi - S₀.psi).toNat T Ttop := by
      have h' : UpFlipPath (rectBoard n m) (T.transpose.psi - S₀.psi).toNat
          Ttop.transpose T.transpose := by
        simpa [Ttop, Tiling.transpose_transpose] using hpath_nm
      exact upFlipPath_transpose_iff.mp h'
    have hpsi := upFlipPath_psi hpath_mn
    have hle : T.psi ≤ Ttop.psi := by omega
    have hlen : (T.transpose.psi - S₀.psi).toNat = (Ttop.psi - T.psi).toNat := by omega
    exact ⟨hlen ▸ hpath_mn, hle⟩
  let R : ℕ := (Ttop.psi - T₀.psi).toNat
  have hpath_R : UpFlipPath (rectBoard m n) R T₀ Ttop := (hfrom Ttop).1
  have hzero : ∀ k > R, tilingRankCount (rectBoard m n) k = 0 := by
    intro k hk
    rw [tilingRankCount_eq_card_psi (isYoungBoard_rectBoard m n) hT₀min k,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T _
    have h1 := (hfrom T).2
    have h2 := (hto T).2
    have h3 := (hfrom Ttop).2
    omega
  have htop_one : tilingRankCount (rectBoard m n) R = 1 := by
    rw [tilingRankCount_eq_card_psi (isYoungBoard_rectBoard m n) hT₀min R]
    have hfilt : (Finset.univ.filter fun T : Tiling (rectBoard m n) =>
        T.psi = T₀.psi + (R : ℤ)) = {Ttop} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hpsiT
        have hle := (hto T).2
        have h3 := (hfrom Ttop).2
        have hpsi_eq : Ttop.psi = T.psi := by omega
        have hpath0 : UpFlipPath (rectBoard m n) 0 T Ttop := by
          have hp := (hto T).1
          have hz : (Ttop.psi - T.psi).toNat = 0 := by omega
          exact hz ▸ hp
        cases hpath0
        rfl
      · rintro rfl
        have h3 := (hfrom Ttop).2
        omega
    rw [hfilt, Finset.card_singleton]
  exact ⟨T₀, Ttop, R, huniq_min, huniq_max, hpath_R, hfrom, hto, hzero, htop_one⟩

/-- **Unconditional Transpose Rank-Reversal Theorem**:
For any tileable rectangle `m × n` with top rank `R`, transposing to `n × m` reverses
the flip-rank sequence (`r_k(n × m) = r_{R - k}(m × n)` for all `k ≤ R`). -/
theorem tilingRankCount_rectBoard_transpose_uncond {m n : ℕ}
    (hne : Nonempty (Tiling (rectBoard m n))) :
    ∃ R : ℕ,
      tilingRankCount (rectBoard m n) R = 1 ∧
      (∀ k > R, tilingRankCount (rectBoard m n) k = 0) ∧
      (∀ k > R, tilingRankCount (rectBoard n m) k = 0) ∧
      (∀ k ≤ R, tilingRankCount (rectBoard n m) k = tilingRankCount (rectBoard m n) (R - k)) := by
  rcases rectBoard_unique_min_max_and_topRank hne with
    ⟨T₀, Ttop, R, huniq_min, huniq_max, hpath_R, _, hto, hzero_mn, htop_one⟩
  have hrev : ∀ k ≤ R, tilingRankCount (rectBoard n m) k = tilingRankCount (rectBoard m n) (R - k) :=
    tilingRankCount_rectBoard_transpose hne (fun T₀' hT₀' => by
      have hEq : T₀' = T₀ := (huniq_min T₀').mp hT₀'
      subst hEq
      exact ⟨Ttop, (huniq_max Ttop).mpr rfl, hpath_R, fun T' => ⟨_, (hto T').1⟩⟩)
  have hne_nm : Nonempty (Tiling (rectBoard n m)) := ⟨T₀.transpose⟩
  have hzero_nm : ∀ k > R, tilingRankCount (rectBoard n m) k = 0 := by
    intro k hk
    have htr_min : IsMinimalTiling (rectBoard n m) Ttop.transpose := by
      intro S hup
      exact (huniq_max Ttop).mpr rfl S.transpose
        (upFlip_transpose_iff.mp (by simpa [Tiling.transpose_transpose] using hup))
    rw [tilingRankCount_eq_card_psi (isYoungBoard_rectBoard n m) htr_min k,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _
    have hfrom_S : UpFlipPath (rectBoard m n) (S.transpose.psi - T₀.psi).toNat T₀ S.transpose := by
      rcases young_unique_minimal_and_graded (isYoungBoard_rectBoard m n) hne with
        ⟨T₁, _, huniq₁, _, hfrom₁⟩
      have h1 : T₁ = T₀ := (huniq_min T₁).mp ((huniq₁ T₁).mpr rfl)
      subst h1
      exact (hfrom₁ S.transpose).1
    have hpath_nm : UpFlipPath (rectBoard n m) (S.transpose.psi - T₀.psi).toNat S T₀.transpose := by
      have := upFlipPath_transpose_iff.mpr hfrom_S
      simpa [Tiling.transpose_transpose] using this
    have hpath_top_nm : UpFlipPath (rectBoard n m) R Ttop.transpose T₀.transpose :=
      upFlipPath_transpose_iff.mpr hpath_R
    have hpsi1 := upFlipPath_psi hpath_nm
    have hpsi2 := upFlipPath_psi hpath_top_nm
    omega
  exact ⟨R, htop_one, hzero_mn, hzero_nm, hrev⟩

/-- On a tileable rectangle, any flip-reversing bijection of the tilings gives a palindromic rank sequence through the top rank `R`. -/
theorem rectBoard_palindromic_of_antiAut {m n : ℕ}
    (hne : Nonempty (Tiling (rectBoard m n)))
    (σ : Tiling (rectBoard m n) ≃ Tiling (rectBoard m n))
    (hanti : ∀ T₁ T₂, UpFlip (rectBoard m n) (σ T₂) (σ T₁) ↔ UpFlip (rectBoard m n) T₁ T₂) :
    ∃ R : ℕ,
      (∀ k > R, tilingRankCount (rectBoard m n) k = 0) ∧
      tilingRankCount (rectBoard m n) R = 1 ∧
      (∀ k ≤ R, tilingRankCount (rectBoard m n) k = tilingRankCount (rectBoard m n) (R - k)) ∧
      IsSymmetric (rankCountList (rectBoard m n) R) := by
  classical
  have hpath_anti : ∀ {k : ℕ} {T₁ T₂ : Tiling (rectBoard m n)},
      UpFlipPath (rectBoard m n) k (σ T₂) (σ T₁) ↔ UpFlipPath (rectBoard m n) k T₁ T₂ := by
    have hfwd : ∀ (f : Tiling (rectBoard m n) → Tiling (rectBoard m n)),
        (∀ A C, UpFlip (rectBoard m n) A C → UpFlip (rectBoard m n) (f C) (f A)) →
        ∀ {k : ℕ} {A C : Tiling (rectBoard m n)},
        UpFlipPath (rectBoard m n) k A C → UpFlipPath (rectBoard m n) k (f C) (f A) := by
      intro f hf k A C hp
      induction hp with
      | refl => exact UpFlipPath.refl _
      | step hstep _ ih => exact ih.snoc (hf _ _ hstep)
    have hanti_symm : ∀ A C, UpFlip (rectBoard m n) A C →
        UpFlip (rectBoard m n) (σ.symm C) (σ.symm A) := by
      intro A C h
      have h1 : UpFlip (rectBoard m n) (σ (σ.symm A)) (σ (σ.symm C)) := by simpa using h
      exact (hanti (σ.symm C) (σ.symm A)).mp h1
    intro k T₁ T₂
    refine ⟨fun hp => ?_, fun hp => hfwd σ (fun A C h => (hanti A C).mpr h) hp⟩
    simpa using hfwd σ.symm hanti_symm hp
  rcases rectBoard_unique_min_max_and_topRank hne with
    ⟨T₀, Ttop, R, huniq_min, huniq_max, hpath_R, hfrom, hto, hzero, htop_one⟩
  have hσ_T₀ : σ T₀ = Ttop := by
    rw [← huniq_max]
    intro T' hup
    have hup' : UpFlip (rectBoard m n) (σ.symm T') T₀ :=
      (hanti _ _).mp (by simpa using hup)
    exact (huniq_min T₀).mpr rfl (σ.symm T') hup'
  have hpal : ∀ k ≤ R, tilingRankCount (rectBoard m n) k = tilingRankCount (rectBoard m n) (R - k) := by
    intro k hk
    rw [tilingRankCount_eq_rankCountFrom huniq_min, tilingRankCount_eq_rankCountFrom huniq_min]
    unfold rankCountFrom
    refine Finset.card_bij (fun T _ => σ T) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      have hback : UpFlipPath (rectBoard m n) k (σ T) Ttop := by
        rw [← hσ_T₀]
        exact hpath_anti.mpr hT
      have hfrom_σT := (hfrom (σ T)).1
      have hcomb := hfrom_σT.trans hback
      have hlen := upFlipPath_length_unique hcomb hpath_R
      have heq : ((σ T).psi - T₀.psi).toNat = R - k := by omega
      exact heq ▸ hfrom_σT
    · intro T₁ _ T₂ _ hEq
      exact σ.injective hEq
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨σ.symm S, ?_, σ.apply_symm_apply S⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hto_S := (hto S).1
      have hcomb := hS.trans hto_S
      have hlen := upFlipPath_length_unique hcomb hpath_R
      have heq : (Ttop.psi - S.psi).toNat = k := by omega
      have hback : UpFlipPath (rectBoard m n) k (σ (σ.symm S)) (σ T₀) := by
        rw [σ.apply_symm_apply S, hσ_T₀]
        exact heq ▸ hto_S
      exact hpath_anti.mp hback
  have hsym : IsSymmetric (rankCountList (rectBoard m n) R) := by
    unfold IsSymmetric rankCountList
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_ofFn] at h2
      rw [List.getElem_reverse]
      simp only [List.length_ofFn, List.getElem_ofFn]
      exact (hpal i (by omega)).symm
  exact ⟨R, hzero, htop_one, hpal, hsym⟩

/-- Vertical reflection of a domino across an `m`-row rectangle (`(r, c) ↦ (m - 1 - r, c)`). -/
def Domino.vReflect (m : ℕ) : Domino → Domino
  | .horiz r c => .horiz (m - 1 - r) c
  | .vert r c => .vert (m - 2 - r) c

theorem Domino.cells_vReflect {m n : ℕ} {d : Domino} (hd : d.cells ⊆ rectBoard m n) :
    (d.vReflect m).cells = d.cells.image (fun p : ℕ × ℕ => (m - 1 - p.1, p.2)) := by
  cases d with
  | horiz r c =>
    simp [Domino.vReflect, Domino.cells]
  | vert r c =>
    have hr1 : r + 1 < m := (mem_rectBoard.mp (hd (Domino.mem_cells_vert.mpr (Or.inr ⟨rfl, rfl⟩)))).1
    simp only [Domino.vReflect, Domino.cells, Finset.image_insert, Finset.image_singleton]
    rw [show m - 2 - r + 1 = m - 1 - r by omega, show m - 1 - (r + 1) = m - 2 - r by omega]
    exact Finset.pair_comm _ _

theorem Domino.vReflect_vReflect {m n : ℕ} {d : Domino} (hd : d.cells ⊆ rectBoard m n) :
    (d.vReflect m).vReflect m = d := by
  cases d with
  | horiz r c =>
    have hr : r < m := (mem_rectBoard.mp (hd (Domino.mem_cells_horiz.mpr (Or.inl ⟨rfl, rfl⟩)))).1
    simp [Domino.vReflect]; omega
  | vert r c =>
    have hr1 : r + 1 < m := (mem_rectBoard.mp (hd (Domino.mem_cells_vert.mpr (Or.inr ⟨rfl, rfl⟩)))).1
    simp [Domino.vReflect]; omega

/-- Vertically reflecting a tiling of `rectBoard m n`. -/
def Tiling.vReflect {m n : ℕ} (T : Tiling (rectBoard m n)) : Tiling (rectBoard m n) where
  doms := T.doms.image (Domino.vReflect m)
  subset_board := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨d₀, hd₀, rfl⟩
    intro p hp
    rw [Domino.cells_vReflect (T.subset_board d₀ hd₀), Finset.mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hqB := mem_rectBoard.mp (T.subset_board d₀ hd₀ hq)
    exact mem_rectBoard.mpr ⟨by omega, hqB.2⟩
  pairwise_disjoint := by
    intro d₁ hd₁ d₂ hd₂ hne
    simp only [Finset.mem_coe, Finset.mem_image] at hd₁ hd₂
    rcases hd₁ with ⟨a₁, ha₁, rfl⟩
    rcases hd₂ with ⟨a₂, ha₂, rfl⟩
    have hnea : a₁ ≠ a₂ := fun h => hne (congrArg (Domino.vReflect m) h)
    rw [Function.onFun, Domino.cells_vReflect (T.subset_board a₁ ha₁),
      Domino.cells_vReflect (T.subset_board a₂ ha₂), Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨q₂, hq₂, heq⟩
    have hq₁B := mem_rectBoard.mp (T.subset_board a₁ ha₁ hq₁)
    have hq₂B := mem_rectBoard.mp (T.subset_board a₂ ha₂ hq₂)
    have hqeq : q₁ = q₂ := by
      rcases q₁ with ⟨r₁, c₁⟩
      rcases q₂ with ⟨r₂, c₂⟩
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by omega) heq.2.symm
    exact Finset.disjoint_left.mp (T.pairwise_disjoint ha₁ ha₂ hnea) hq₁ (hqeq ▸ hq₂)
  biUnion_eq := by
    ext ⟨r, c⟩
    simp only [Finset.mem_biUnion, Finset.mem_image, mem_rectBoard]
    constructor
    · rintro ⟨_, ⟨d₀, hd₀, rfl⟩, hp⟩
      rw [Domino.cells_vReflect (T.subset_board d₀ hd₀), Finset.mem_image] at hp
      rcases hp with ⟨q, hq, hEq⟩
      have hqB := mem_rectBoard.mp (T.subset_board d₀ hd₀ hq)
      simp only [Prod.mk.injEq] at hEq
      exact ⟨by omega, hEq.2 ▸ hqB.2⟩
    · rintro ⟨hr, hc⟩
      have hmem : (m - 1 - r, c) ∈ rectBoard m n := mem_rectBoard.mpr ⟨by omega, hc⟩
      rcases T.exists_unique_cover hmem with ⟨d₀, ⟨hd₀, hpd₀⟩, _⟩
      refine ⟨d₀.vReflect m, ⟨d₀, hd₀, rfl⟩, ?_⟩
      rw [Domino.cells_vReflect (T.subset_board d₀ hd₀), Finset.mem_image]
      exact ⟨(m - 1 - r, c), hpd₀, Prod.ext (by omega) rfl⟩

theorem Tiling.vReflect_vReflect {m n : ℕ} (T : Tiling (rectBoard m n)) :
    T.vReflect.vReflect = T := by
  ext d
  change d ∈ (T.doms.image (Domino.vReflect m)).image (Domino.vReflect m) ↔ d ∈ T.doms
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rwa [Domino.vReflect_vReflect (T.subset_board a ha)]
  · intro hd
    exact ⟨d.vReflect m, ⟨d, hd, rfl⟩, Domino.vReflect_vReflect (T.subset_board d hd)⟩

/-- Vertical-reflection involution on `Tiling (rectBoard m n)`. -/
def vReflectEquiv (m n : ℕ) : Tiling (rectBoard m n) ≃ Tiling (rectBoard m n) where
  toFun := Tiling.vReflect
  invFun := Tiling.vReflect
  left_inv := Tiling.vReflect_vReflect
  right_inv := Tiling.vReflect_vReflect

private theorem hPair_image_vReflect {m r c : ℕ} (hr : r + 1 < m) :
    (hPair r c).image (Domino.vReflect m) = hPair (m - 2 - r) c := by
  ext d
  simp only [hPair, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl | rfl, rfl⟩
    · right; simp [Domino.vReflect]; omega
    · left; simp [Domino.vReflect]; omega
  · rintro (rfl | rfl)
    · exact ⟨Domino.horiz (r + 1) c, Or.inr rfl, by simp [Domino.vReflect]; omega⟩
    · exact ⟨Domino.horiz r c, Or.inl rfl, by simp [Domino.vReflect]; omega⟩

private theorem vPair_image_vReflect {m r c : ℕ} :
    (vPair r c).image (Domino.vReflect m) = vPair (m - 2 - r) c := by
  ext d
  simp only [vPair, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl | rfl, rfl⟩ <;> simp [Domino.vReflect]
  · rintro (rfl | rfl)
    · exact ⟨Domino.vert r c, Or.inl rfl, rfl⟩
    · exact ⟨Domino.vert r (c + 1), Or.inr rfl, rfl⟩

private theorem isBlue_vReflect_of_odd {m r c : ℕ} (hodd : Odd m) (hr : r + 1 < m) :
    isBlue (m - 2 - r) c = !isBlue r c := by
  rcases hodd with ⟨k, rfl⟩
  cases hb : isBlue r c with
  | true =>
    have h0 := (isBlue_iff r c).mp hb
    rw [Bool.not_true, isBlue_false_iff]
    omega
  | false =>
    have h1 := (isBlue_false_iff r c).mp hb
    rw [Bool.not_false, isBlue_iff]
    omega

private theorem image_sdiff_vReflect {m n : ℕ} (T : Tiling (rectBoard m n))
    (P : Finset Domino) (hP : P ⊆ T.doms) :
    (T.doms \ P).image (Domino.vReflect m) =
      T.doms.image (Domino.vReflect m) \ P.image (Domino.vReflect m) := by
  ext d
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨a, ⟨haT, haP⟩, rfl⟩
    refine ⟨⟨a, haT, rfl⟩, ?_⟩
    rintro ⟨b, hbP, hEq⟩
    have hbT : b ∈ T.doms := hP hbP
    have hab : b = a := by
      have h1 := Domino.vReflect_vReflect (T.subset_board b hbT)
      have h2 := Domino.vReflect_vReflect (T.subset_board a haT)
      rw [hEq] at h1
      exact h1.symm.trans h2
    exact haP (hab ▸ hbP)
  · rintro ⟨⟨a, haT, rfl⟩, hnot⟩
    refine ⟨a, ⟨haT, fun haP => hnot ⟨a, haP, rfl⟩⟩, rfl⟩

/-- When `m` is odd, vertical reflection reverses every upward flip on `rectBoard m n`. -/
theorem upFlip_vReflect_iff {m n : ℕ} (hodd : Odd m) {T₁ T₂ : Tiling (rectBoard m n)} :
    UpFlip (rectBoard m n) T₂.vReflect T₁.vReflect ↔ UpFlip (rectBoard m n) T₁ T₂ := by
  suffices hfwd : ∀ {A C : Tiling (rectBoard m n)},
      UpFlip (rectBoard m n) A C → UpFlip (rectBoard m n) C.vReflect A.vReflect by
    refine ⟨fun h => ?_, hfwd⟩
    have h' := hfwd h
    rwa [Tiling.vReflect_vReflect, Tiling.vReflect_vReflect] at h'
  intro A C h
  rcases h with ⟨r, c, hrc⟩
  unfold UpFlipAt at hrc
  cases hb : isBlue r c with
  | true =>
    simp only [hb, ↓reduceIte] at hrc
    rcases hrc with ⟨hsub, hdom⟩
    have hr1 : r + 1 < m := by
      have hmem : Domino.horiz (r + 1) c ∈ A.doms := hsub (by simp [hPair])
      exact (mem_rectBoard.mp (A.subset_board _ hmem (Domino.mem_cells_horiz.mpr (Or.inl ⟨rfl, rfl⟩)))).1
    refine ⟨m - 2 - r, c, ?_⟩
    unfold UpFlipAt
    rw [isBlue_vReflect_of_odd hodd hr1, hb]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hdisj := disjoint_sdiff_vPair A hsub
    have hsubC : vPair r c ⊆ C.doms := by rw [hdom]; exact Finset.subset_union_right
    have hback : A.doms = (C.doms \ vPair r c) ∪ hPair r c := by
      rw [hdom, Finset.union_sdiff_cancel_right hdisj, Finset.sdiff_union_of_subset hsub]
    constructor
    · rw [← vPair_image_vReflect]
      exact Finset.image_subset_image hsubC
    · change A.doms.image (Domino.vReflect m) =
        (C.doms.image (Domino.vReflect m) \ vPair (m - 2 - r) c) ∪ hPair (m - 2 - r) c
      rw [hback, Finset.image_union, hPair_image_vReflect hr1, ← vPair_image_vReflect,
        image_sdiff_vReflect C (vPair r c) hsubC]
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hrc
    rcases hrc with ⟨hsub, hdom⟩
    have hr1 : r + 1 < m := by
      have hmem : Domino.vert r c ∈ A.doms := hsub (by simp [vPair])
      exact (mem_rectBoard.mp (A.subset_board _ hmem (Domino.mem_cells_vert.mpr (Or.inr ⟨rfl, rfl⟩)))).1
    refine ⟨m - 2 - r, c, ?_⟩
    unfold UpFlipAt
    rw [isBlue_vReflect_of_odd hodd hr1, hb]
    simp only [Bool.not_false, ↓reduceIte]
    have hdisj := disjoint_sdiff_hPair A hsub
    have hsubC : hPair r c ⊆ C.doms := by rw [hdom]; exact Finset.subset_union_right
    have hback : A.doms = (C.doms \ hPair r c) ∪ vPair r c := by
      rw [hdom, Finset.union_sdiff_cancel_right hdisj, Finset.sdiff_union_of_subset hsub]
    constructor
    · rw [← hPair_image_vReflect hr1]
      exact Finset.image_subset_image hsubC
    · change A.doms.image (Domino.vReflect m) =
        (C.doms.image (Domino.vReflect m) \ hPair (m - 2 - r) c) ∪ vPair (m - 2 - r) c
      rw [hback, Finset.image_union, vPair_image_vReflect, ← hPair_image_vReflect hr1,
        image_sdiff_vReflect C (hPair r c) hsubC]

/-- Horizontal-reflection involution on `Tiling (rectBoard m n)`, realized by conjugating
vertical reflection on `rectBoard n m` by board transposition. -/
def hReflectEquiv (m n : ℕ) : Tiling (rectBoard m n) ≃ Tiling (rectBoard m n) :=
  (transposeEquiv m n).trans ((vReflectEquiv n m).trans (transposeEquiv n m))

/-- When `n` is odd, horizontal reflection reverses every upward flip on `rectBoard m n`. -/
theorem upFlip_hReflect_iff {m n : ℕ} (hodd : Odd n) {T₁ T₂ : Tiling (rectBoard m n)} :
    UpFlip (rectBoard m n) (hReflectEquiv m n T₂) (hReflectEquiv m n T₁) ↔
      UpFlip (rectBoard m n) T₁ T₂ := by
  change UpFlip (rectBoard m n) (T₂.transpose.vReflect.transpose) (T₁.transpose.vReflect.transpose) ↔
    UpFlip (rectBoard m n) T₁ T₂
  rw [upFlip_transpose_iff, upFlip_vReflect_iff hodd, upFlip_transpose_iff]

/-- **Proposition 4(1) — Forced Self-Duality and Palindromy**:
For every tileable rectangle `m × n` (`Even (m * n)`), if `m` is odd, `n` is odd, or `m = n`,
then the flip lattice `L(m, n)` admits a flip-reversing anti-automorphism and its rank sequence
is palindromic (`r_k = r_{R - k}` and `IsSymmetric`). -/
theorem rectBoard_selfDual_and_palindromic {m n : ℕ} (heven : Even (m * n))
    (hcond : Odd m ∨ Odd n ∨ m = n) :
    (∃ σ : Tiling (rectBoard m n) ≃ Tiling (rectBoard m n),
      ∀ T₁ T₂, UpFlip (rectBoard m n) (σ T₂) (σ T₁) ↔ UpFlip (rectBoard m n) T₁ T₂) ∧
    (∃ R : ℕ,
      (∀ k > R, tilingRankCount (rectBoard m n) k = 0) ∧
      tilingRankCount (rectBoard m n) R = 1 ∧
      (∀ k ≤ R, tilingRankCount (rectBoard m n) k = tilingRankCount (rectBoard m n) (R - k)) ∧
      IsSymmetric (rankCountList (rectBoard m n) R)) := by
  have hne := rectBoard_tileable_of_even heven
  have hanti : ∃ σ : Tiling (rectBoard m n) ≃ Tiling (rectBoard m n),
      ∀ T₁ T₂, UpFlip (rectBoard m n) (σ T₂) (σ T₁) ↔ UpFlip (rectBoard m n) T₁ T₂ := by
    rcases hcond with hm | hn | rfl
    · exact ⟨vReflectEquiv m n, fun _ _ => upFlip_vReflect_iff hm⟩
    · exact ⟨hReflectEquiv m n, fun _ _ => upFlip_hReflect_iff hn⟩
    · exact ⟨transposeEquiv m m, fun _ _ => upFlip_transpose_iff⟩
  rcases hanti with ⟨σ, hσ⟩
  exact ⟨⟨σ, hσ⟩, rectBoard_palindromic_of_antiAut hne σ hσ⟩

/-! ## Part 2: Rolle's Theorem, Newton's Inequality, and Non-Real-Rootedness (Proposition 4(2)) -/

/-- The real rank generating polynomial `∑_{i=0}^{maxRank} r_i X^i ∈ ℝ[X]` of a board `B`. -/
noncomputable def rankPolyReal (B : Board) (maxRank : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (maxRank + 1),
    Polynomial.C (tilingRankCount B i : ℝ) * Polynomial.X ^ i

theorem coeff_rankPolyReal (B : Board) (maxRank i : ℕ) :
    (rankPolyReal B maxRank).coeff i =
      if i ≤ maxRank then (tilingRankCount B i : ℝ) else 0 := by
  unfold rankPolyReal
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hi : i ≤ maxRank
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [Ne.symm hbi]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hlt : b < maxRank + 1 := Finset.mem_range.mp hb
    have hne : i ≠ b := by omega
    simp [hne]

/-- Real-rootedness (`Polynomial.Splits`) is preserved by polynomial reversal over `ℝ`. -/
theorem splits_reverse_real {f : Polynomial ℝ} (hf : f.Splits) : f.reverse.Splits := by
  induction hf using Submonoid.closure_induction with
  | mem p hp =>
    rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · simp
    · by_cases ha : a = 0
      · subst ha
        simp only [map_zero, add_zero]
        have hX : (Polynomial.X : Polynomial ℝ).reverse = 1 := by
          have h1 := Polynomial.reverse_mul_X (1 : Polynomial ℝ)
          rw [one_mul, show (1 : Polynomial ℝ) = Polynomial.C 1 from rfl, Polynomial.reverse_C] at h1
          exact h1
        rw [hX]
        exact Polynomial.Splits.one
      · have hrev : (Polynomial.X + Polynomial.C a).reverse =
            Polynomial.C a * (Polynomial.X + Polynomial.C a⁻¹) := by
          ext n
          match n with
          | 0 =>
            simp [Polynomial.coeff_reverse, Polynomial.revAt, mul_inv_cancel₀ ha]
          | 1 =>
            simp [Polynomial.coeff_reverse, Polynomial.revAt]
          | n + 2 =>
            have hrevAt : Polynomial.revAt 1 (n + 2) = n + 2 := by
              change (if n + 2 ≤ 1 then 1 - (n + 2) else n + 2) = n + 2
              simp [show ¬ (n + 2 ≤ 1) by omega]
            rw [Polynomial.coeff_reverse, Polynomial.natDegree_X_add_C, hrevAt]
            simp [Polynomial.coeff_X]
        rw [hrev]
        exact (Polynomial.Splits.C a).mul (Polynomial.Splits.X_add_C a⁻¹)
  | one =>
    rw [show (1 : Polynomial ℝ) = Polynomial.C 1 from rfl, Polynomial.reverse_C]
    exact Polynomial.Splits.one
  | mul x y _ _ hx hy =>
    rw [Polynomial.reverse_mul_of_domain]
    exact hx.mul hy

private theorem sum_count_le_card {α : Type*} [DecidableEq α] (s : Finset α) (m : Multiset α) :
    ∑ x ∈ s, m.count x ≤ m.card := by
  have hcard : m.card = ∑ x ∈ m.toFinset, m.count x :=
    (Multiset.toFinset_sum_count_eq m).symm
  have hsub : ∑ x ∈ s, m.count x ≤ ∑ x ∈ s ∪ m.toFinset, m.count x :=
    Finset.sum_le_sum_of_subset (Finset.subset_union_left)
  have heq : ∑ x ∈ s ∪ m.toFinset, m.count x = ∑ x ∈ m.toFinset, m.count x := by
    symm
    refine Finset.sum_subset Finset.subset_union_right fun x _ hnot => ?_
    exact Multiset.count_eq_zero.mpr (by simpa using hnot)
  omega

/-- **Rolle's Theorem for Splitting Polynomials over `ℝ`**:
If `f : ℝ[X]` splits over `ℝ`, then `f.derivative` also splits over `ℝ`. -/
theorem splits_derivative_real {f : Polynomial ℝ} (hf : f.Splits) : f.derivative.Splits := by
  by_cases hdeg : f.natDegree ≤ 1
  · apply Polynomial.Splits.of_natDegree_eq_zero
    have hle := Polynomial.natDegree_derivative_le f
    omega
  · push Not at hdeg
    have hf0 : f ≠ 0 := by
      intro h0; subst h0; simp at hdeg
    have hlead : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
    have hderiv_coeff : f.derivative.coeff (f.natDegree - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative]
      have hsub : f.natDegree - 1 + 1 = f.natDegree := by omega
      rw [hsub]
      have hcast : ((f.natDegree - 1 : ℕ) : ℝ) + 1 = (f.natDegree : ℝ) := by exact_mod_cast hsub
      rw [hcast]
      exact mul_ne_zero hlead (Nat.cast_ne_zero.mpr (by omega))
    have hderiv0 : f.derivative ≠ 0 := fun h => by simp [h] at hderiv_coeff
    have hderiv_deg : f.derivative.natDegree = f.natDegree - 1 := by
      apply le_antisymm (Polynomial.natDegree_derivative_le f)
      exact Polynomial.le_natDegree_of_ne_zero hderiv_coeff
    rw [Polynomial.splits_iff_card_roots]
    apply le_antisymm (Polynomial.card_roots' f.derivative)
    let S : Finset ℝ := f.roots.toFinset
    let L : List ℝ := S.sort (· ≤ ·)
    have hL_len : L.length = S.card := Finset.length_sort (· ≤ ·)
    have hL_nodup : L.Nodup := Finset.sort_nodup S (· ≤ ·)
    have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have hL_strict : L.Pairwise (· < ·) := by
      refine List.Pairwise.imp_of_mem ?_ (hL_sorted.and hL_nodup)
      intro a b _ _ ⟨hle, hne⟩
      exact lt_of_le_of_ne hle hne
    have hL_mono : ∀ (i j : ℕ) (hj : j < L.length) (hij : i < j),
        L[i]'(lt_trans hij hj) < L[j] :=
      fun i j hj hij => List.pairwise_iff_getElem.mp hL_strict i j (lt_trans hij hj) hj hij
    have hL_mem : ∀ x : ℝ, x ∈ L ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
    have hS_ne : 0 < S.card := by
      by_contra h0
      have hcard0 : S.card = 0 := by omega
      have hremp : f.roots = 0 := Multiset.toFinset_eq_empty.mp (Finset.card_eq_zero.mp hcard0)
      have := hf.natDegree_eq_card_roots
      rw [hremp] at this
      simp at this
      omega
    have hex_crit : ∀ i : Fin (L.length - 1),
        ∃ c : ℝ, L[i.val]'(by omega) < c ∧ c < L[i.val + 1]'(by omega) ∧
          f.derivative.eval c = 0 := by
      intro i
      have hi1 : i.val + 1 < L.length := by omega
      have hi0 : i.val < L.length := by omega
      have hlt : L[i.val]'hi0 < L[i.val + 1]'hi1 := hL_mono i.val (i.val + 1) hi1 (by omega)
      have ha_root : f.eval (L[i.val]'hi0) = 0 := by
        have hmem : L[i.val]'hi0 ∈ f.roots :=
          Multiset.mem_toFinset.mp ((hL_mem _).mp (List.getElem_mem hi0))
        exact (Polynomial.mem_roots hf0).mp hmem
      have hb_root : f.eval (L[i.val + 1]'hi1) = 0 := by
        have hmem : L[i.val + 1]'hi1 ∈ f.roots :=
          Multiset.mem_toFinset.mp ((hL_mem _).mp (List.getElem_mem hi1))
        exact (Polynomial.mem_roots hf0).mp hmem
      obtain ⟨c, ⟨hca, hcb⟩, hdc⟩ := exists_deriv_eq_zero hlt
        f.continuous.continuousOn (ha_root.trans hb_root.symm)
      rw [Polynomial.deriv] at hdc
      exact ⟨c, hca, hcb, hdc⟩
    choose crit hcrit_lo hcrit_hi hcrit_zero using hex_crit
    have hcrit_inj : Function.Injective crit := by
      intro i j hEq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have h1 : crit i < L[i.val + 1]'(by omega) := hcrit_hi i
        have h2 : L[i.val + 1]'(by omega) ≤ L[j.val]'(by omega) := by
          rcases lt_or_eq_of_le (show i.val + 1 ≤ j.val by omega) with h | h
          · exact le_of_lt (hL_mono (i.val + 1) j.val (by omega) h)
          · simp [h]
        have h3 : L[j.val]'(by omega) < crit j := hcrit_lo j
        linarith [hEq]
      · have h1 : crit j < L[j.val + 1]'(by omega) := hcrit_hi j
        have h2 : L[j.val + 1]'(by omega) ≤ L[i.val]'(by omega) := by
          rcases lt_or_eq_of_le (show j.val + 1 ≤ i.val by omega) with h | h
          · exact le_of_lt (hL_mono (j.val + 1) i.val (by omega) h)
          · simp [h]
        have h3 : L[i.val]'(by omega) < crit i := hcrit_lo i
        linarith [hEq]
    let Cset : Finset ℝ := Finset.univ.image crit
    have hCset_card : Cset.card = S.card - 1 := by
      rw [Finset.card_image_of_injective _ hcrit_inj, Finset.card_univ, Fintype.card_fin, hL_len]
    have hdisj : Disjoint S Cset := by
      rw [Finset.disjoint_left]
      intro x hxS hxC
      rcases Finset.mem_image.mp hxC with ⟨i, _, rfl⟩
      have hxL : crit i ∈ L := (hL_mem _).mpr hxS
      rcases List.mem_iff_getElem.mp hxL with ⟨j, hj, hLj⟩
      have hlo := hcrit_lo i
      have hhi := hcrit_hi i
      by_cases hji : j ≤ i.val
      · have hle : L[j]'hj ≤ L[i.val]'(by omega) := by
          rcases lt_or_eq_of_le hji with h | h
          · exact le_of_lt (hL_mono j i.val (by omega) h)
          · simp [h]
        linarith
      · have hle : L[i.val + 1]'(by omega) ≤ L[j]'hj := by
          rcases lt_or_eq_of_le (show i.val + 1 ≤ j by omega) with h | h
          · exact le_of_lt (hL_mono (i.val + 1) j hj h)
          · simp [h]
        linarith
    have hle_total := sum_count_le_card (S ∪ Cset) f.derivative.roots
    rw [Finset.sum_union hdisj] at hle_total
    have hS_bound : ∑ r ∈ S, (f.roots.count r - 1) ≤ ∑ r ∈ S, f.derivative.roots.count r := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Polynomial.count_roots, Polynomial.count_roots]
      exact Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity f r
    have hC_bound : Cset.card ≤ ∑ c ∈ Cset, f.derivative.roots.count c := by
      have h1 : Cset.card = ∑ _c ∈ Cset, (1 : ℕ) := by simp
      rw [h1]
      refine Finset.sum_le_sum fun c hc => ?_
      rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
      have hmem : crit i ∈ f.derivative.roots :=
        (Polynomial.mem_roots hderiv0).mpr (hcrit_zero i)
      exact Multiset.one_le_count_iff_mem.mpr hmem
    have hS_sum : (∑ r ∈ S, (f.roots.count r - 1)) + S.card = f.roots.card := by
      have hge1 : ∀ r ∈ S, 1 ≤ f.roots.count r := fun r hr =>
        Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hr)
      have hadd : (∑ r ∈ S, (f.roots.count r - 1)) + ∑ _r ∈ S, (1 : ℕ) =
          ∑ r ∈ S, f.roots.count r := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have := hge1 r hr
        omega
      have htot : ∑ r ∈ S, f.roots.count r = f.roots.card :=
        Multiset.toFinset_sum_count_eq f.roots
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hadd
      omega
    have hf_deg_eq : f.natDegree = f.roots.card := hf.natDegree_eq_card_roots
    omega

theorem splits_iterate_derivative_real {f : Polynomial ℝ} (hf : f.Splits) (k : ℕ) :
    (Polynomial.derivative^[k] f).Splits := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact splits_derivative_real ih

/-- Any real-rooted quadratic `Q : ℝ[X]` (`Q.natDegree = 2`) has nonnegative discriminant
`(Q.coeff 1)^2 ≥ 4 * Q.coeff 2 * Q.coeff 0`. -/
theorem quadratic_discriminant_nonneg_of_splits {Q : Polynomial ℝ}
    (hQ : Q.Splits) (hdeg : Q.natDegree = 2) :
    4 * Q.coeff 2 * Q.coeff 0 ≤ Q.coeff 1 * Q.coeff 1 := by
  have hcard : Q.roots.card = 2 := by rw [← hQ.natDegree_eq_card_roots, hdeg]
  rcases Multiset.card_eq_two.mp hcard with ⟨r₁, r₂, hr⟩
  set a : ℝ := Q.leadingCoeff
  have hprod : Q = Polynomial.C a * Polynomial.X ^ 2 +
      Polynomial.C (-a * (r₁ + r₂)) * Polynomial.X + Polynomial.C (a * (r₁ * r₂)) := by
    have h1 : Q = Polynomial.C a * ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) := by
      conv_lhs => rw [hQ.eq_prod_roots, hr]
      simp [a]
    rw [h1]
    simp only [map_mul, map_neg, map_add]
    ring
  have hc2 : Q.coeff 2 = a := by
    rw [← hdeg]; rfl
  have hc1 : Q.coeff 1 = -a * (r₁ + r₂) := by
    rw [hprod]; simp
  have hc0 : Q.coeff 0 = a * (r₁ * r₂) := by
    rw [hprod]; simp
  rw [hc2, hc1, hc0]
  nlinarith [sq_nonneg (a * (r₁ - r₂))]

private theorem natDegree_iterate_derivative_le_real (f : Polynomial ℝ) (k : ℕ) :
    (Polynomial.derivative^[k] f).natDegree ≤ f.natDegree - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 := Polynomial.natDegree_derivative_le (Polynomial.derivative^[k] f)
    omega

private theorem natDegree_iterate_derivative_real {f : Polynomial ℝ} {k : ℕ}
    (hk : k ≤ f.natDegree) :
    (Polynomial.derivative^[k] f).natDegree = f.natDegree - k := by
  by_cases hf0 : f = 0
  · subst hf0; simp at hk; subst hk; simp
  · have hcoeff : (Polynomial.derivative^[k] f).coeff (f.natDegree - k) ≠ 0 := by
      rw [Polynomial.coeff_iterate_derivative]
      have hsub : f.natDegree - k + k = f.natDegree := by omega
      rw [hsub, nsmul_eq_mul]
      refine mul_ne_zero ?_ (Polynomial.leadingCoeff_ne_zero.mpr hf0)
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr hk))
    exact le_antisymm (natDegree_iterate_derivative_le_real f k)
      (Polynomial.le_natDegree_of_ne_zero hcoeff)

/-- **Newton's Inequality (Real-Rooted Polynomials)**:
For any real-rooted polynomial `f : ℝ[X]` of degree `d` and every `i` with `i + 2 ≤ d`,
`(i + 2) * (d - i) * (f.coeff i * f.coeff (i + 2)) ≤ (i + 1) * (d - i - 1) * (f.coeff (i + 1))^2`. -/
theorem newton_ineq_of_splits_real {f : Polynomial ℝ} (hf : f.Splits)
    {i : ℕ} (hi : i + 2 ≤ f.natDegree) :
    ((i + 2 : ℝ) * ((f.natDegree - i : ℕ) : ℝ)) * (f.coeff i * f.coeff (i + 2)) ≤
      ((i + 1 : ℝ) * ((f.natDegree - i - 1 : ℕ) : ℝ)) * (f.coeff (i + 1) * f.coeff (i + 1)) := by
  by_cases hci : f.coeff i = 0
  · rw [hci, zero_mul, mul_zero]
    exact mul_nonneg (by positivity) (mul_self_nonneg _)
  · set g : Polynomial ℝ := Polynomial.derivative^[i] f
    have hg_splits : g.Splits := splits_iterate_derivative_real hf i
    have hg_deg : g.natDegree = f.natDegree - i := natDegree_iterate_derivative_real (by omega)
    have hg_c0 : g.coeff 0 ≠ 0 := by
      dsimp only [g]
      rw [Polynomial.coeff_iterate_derivative, zero_add, nsmul_eq_mul]
      refine mul_ne_zero ?_ hci
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr le_rfl))
    have hg_trail : g.natTrailingDegree = 0 :=
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hg_c0)
    set r : Polynomial ℝ := g.reverse
    have hr_splits : r.Splits := splits_reverse_real hg_splits
    have hr_deg : r.natDegree = f.natDegree - i := by
      dsimp only [r]
      rw [Polynomial.reverse_natDegree, hg_deg, hg_trail, Nat.sub_zero]
    set m : ℕ := f.natDegree - i - 2
    set Q : Polynomial ℝ := Polynomial.derivative^[m] r
    have hQ_splits : Q.Splits := splits_iterate_derivative_real hr_splits m
    have hQ_deg : Q.natDegree = 2 := by
      dsimp only [Q]
      rw [natDegree_iterate_derivative_real (by omega), hr_deg]
      omega
    have hdisc := quadratic_discriminant_nonneg_of_splits hQ_splits hQ_deg
    -- Express `Q.coeff 0, Q.coeff 1, Q.coeff 2` directly in terms of `f.coeff i, f.coeff (i+1), f.coeff (i+2)`
    have hr_coeff : ∀ t ≤ 2, r.coeff (f.natDegree - i - t) = g.coeff t := by
      intro t ht
      dsimp only [r]
      rw [Polynomial.coeff_reverse, hg_deg, Polynomial.revAt_le (by omega)]
      congr 1; omega
    have hQ2 : Q.coeff 2 = ((2 + m).descFactorial m : ℝ) * ((i.descFactorial i : ℝ) * f.coeff i) := by
      dsimp only [Q]
      rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul,
        show 2 + m = f.natDegree - i - 0 by omega, hr_coeff 0 (by omega)]
      dsimp only [g]
      rw [Polynomial.coeff_iterate_derivative, zero_add, nsmul_eq_mul]
    have hQ1 : Q.coeff 1 =
        ((1 + m).descFactorial m : ℝ) * (((1 + i).descFactorial i : ℝ) * f.coeff (i + 1)) := by
      dsimp only [Q]
      rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul,
        show 1 + m = f.natDegree - i - 1 by omega, hr_coeff 1 (by omega)]
      dsimp only [g]
      rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul, add_comm 1 i]
    have hQ0 : Q.coeff 0 =
        (m.descFactorial m : ℝ) * (((2 + i).descFactorial i : ℝ) * f.coeff (i + 2)) := by
      dsimp only [Q]
      rw [Polynomial.coeff_iterate_derivative, zero_add, nsmul_eq_mul,
        show m = f.natDegree - i - 2 by omega, hr_coeff 2 (by omega)]
      dsimp only [g]
      rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul, add_comm 2 i]
    -- Reduce descending factorials cleanly via `descFactorial` identities
    have hdf_m1 : (1 + m).descFactorial m = (m + 1) * m.descFactorial m := by
      have h1 : (m + 1).descFactorial (m + 1) = (m + 1).descFactorial m * 1 := by
        rw [Nat.descFactorial_succ]; simp
      have h2 : (m + 1).descFactorial (m + 1) = (m + 1) * m.descFactorial m := by
        rw [Nat.descFactorial_self, Nat.descFactorial_self, Nat.factorial_succ]
      rw [add_comm 1 m]; omega
    have hdf_m2 : 2 * (2 + m).descFactorial m = (m + 2) * (m + 1) * m.descFactorial m := by
      have h1 : (m + 2).descFactorial (m + 2) = (m + 2).descFactorial m * 2 := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ]; simp; ring
      have h2 : (m + 2).descFactorial (m + 2) = (m + 2) * (m + 1) * m.descFactorial m := by
        rw [Nat.descFactorial_self, Nat.descFactorial_self, Nat.factorial_succ, Nat.factorial_succ]
        ring
      rw [add_comm 2 m]; omega
    have hdf_i1 : (1 + i).descFactorial i = (i + 1) * i.descFactorial i := by
      have h1 : (i + 1).descFactorial (i + 1) = (i + 1).descFactorial i * 1 := by
        rw [Nat.descFactorial_succ]; simp
      have h2 : (i + 1).descFactorial (i + 1) = (i + 1) * i.descFactorial i := by
        rw [Nat.descFactorial_self, Nat.descFactorial_self, Nat.factorial_succ]
      rw [add_comm 1 i]; omega
    have hdf_i2 : 2 * (2 + i).descFactorial i = (i + 2) * (i + 1) * i.descFactorial i := by
      have h1 : (i + 2).descFactorial (i + 2) = (i + 2).descFactorial i * 2 := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ]; simp; ring
      have h2 : (i + 2).descFactorial (i + 2) = (i + 2) * (i + 1) * i.descFactorial i := by
        rw [Nat.descFactorial_self, Nat.descFactorial_self, Nat.factorial_succ, Nat.factorial_succ]
        ring
      rw [add_comm 2 i]; omega
    have hm_pos : (0 : ℝ) < (m.descFactorial m : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr le_rfl)
    have hi_pos : (0 : ℝ) < (i.descFactorial i : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr le_rfl)
    have hpos : (0 : ℝ) <
        ((m.descFactorial m : ℝ) * (i.descFactorial i : ℝ)) ^ 2 * ((m + 1 : ℝ) * (i + 1 : ℝ)) := by
      positivity
    have hcast_m1 : ((1 + m).descFactorial m : ℝ) = ((m : ℝ) + 1) * (m.descFactorial m : ℝ) := by
      exact_mod_cast hdf_m1
    have hcast_m2 : 2 * ((2 + m).descFactorial m : ℝ) =
        ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.descFactorial m : ℝ) := by
      exact_mod_cast hdf_m2
    have hcast_i1 : ((1 + i).descFactorial i : ℝ) = ((i : ℝ) + 1) * (i.descFactorial i : ℝ) := by
      exact_mod_cast hdf_i1
    have hcast_i2 : 2 * ((2 + i).descFactorial i : ℝ) =
        ((i : ℝ) + 2) * ((i : ℝ) + 1) * (i.descFactorial i : ℝ) := by
      exact_mod_cast hdf_i2
    have hmd1 : ((f.natDegree - i : ℕ) : ℝ) = (m : ℝ) + 2 := by
      have : f.natDegree - i = m + 2 := by omega
      exact_mod_cast this
    have hmd2 : ((f.natDegree - i - 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
      have : f.natDegree - i - 1 = m + 1 := by omega
      exact_mod_cast this
    rw [hQ2, hQ1, hQ0] at hdisc
    have hL : 4 * (((2 + m).descFactorial m : ℝ) * ((i.descFactorial i : ℝ) * f.coeff i)) *
        ((m.descFactorial m : ℝ) * (((2 + i).descFactorial i : ℝ) * f.coeff (i + 2))) =
        ((m.descFactorial m : ℝ) * (i.descFactorial i : ℝ)) ^ 2 * ((m + 1 : ℝ) * (i + 1 : ℝ)) *
        (((i : ℝ) + 2) * ((m : ℝ) + 2) * (f.coeff i * f.coeff (i + 2))) := by
      calc
        _ = (2 * ((2 + m).descFactorial m : ℝ)) * (2 * ((2 + i).descFactorial i : ℝ)) *
            ((m.descFactorial m : ℝ) * (i.descFactorial i : ℝ) * (f.coeff i * f.coeff (i + 2))) := by
          ring
        _ = (((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.descFactorial m : ℝ)) *
            (((i : ℝ) + 2) * ((i : ℝ) + 1) * (i.descFactorial i : ℝ)) *
            ((m.descFactorial m : ℝ) * (i.descFactorial i : ℝ) * (f.coeff i * f.coeff (i + 2))) := by
          rw [hcast_m2, hcast_i2]
        _ = _ := by ring
    have hR : (((1 + m).descFactorial m : ℝ) * (((1 + i).descFactorial i : ℝ) * f.coeff (i + 1))) *
        (((1 + m).descFactorial m : ℝ) * (((1 + i).descFactorial i : ℝ) * f.coeff (i + 1))) =
        ((m.descFactorial m : ℝ) * (i.descFactorial i : ℝ)) ^ 2 * ((m + 1 : ℝ) * (i + 1 : ℝ)) *
        (((i : ℝ) + 1) * ((m : ℝ) + 1) * (f.coeff (i + 1) * f.coeff (i + 1))) := by
      rw [hcast_m1, hcast_i1]
      ring
    rw [hL, hR] at hdisc
    rw [hmd1, hmd2]
    exact le_of_mul_le_mul_left hdisc hpos

/-- **Log-Concavity of Real-Rooted Polynomials with Nonnegative Coefficients**:
Every polynomial `f : ℝ[X]` that splits over `ℝ` and has nonnegative coefficients satisfies
`f.coeff i * f.coeff (i + 2) ≤ (f.coeff (i + 1))^2` for every `i : ℕ`. -/
theorem logConcave_of_splits_real {f : Polynomial ℝ} (hf : f.Splits)
    (hnn : ∀ j, 0 ≤ f.coeff j) (i : ℕ) :
    f.coeff i * f.coeff (i + 2) ≤ f.coeff (i + 1) * f.coeff (i + 1) := by
  by_cases hi : i + 2 ≤ f.natDegree
  · have hN := newton_ineq_of_splits_real hf hi
    have hprod_nn : 0 ≤ f.coeff i * f.coeff (i + 2) := mul_nonneg (hnn i) (hnn (i + 2))
    have hsq_nn : 0 ≤ f.coeff (i + 1) * f.coeff (i + 1) := mul_self_nonneg _
    have hc1 : ((i + 1 : ℝ) * ((f.natDegree - i - 1 : ℕ) : ℝ)) <
        ((i + 2 : ℝ) * ((f.natDegree - i : ℕ) : ℝ)) := by
      have hsub : ((f.natDegree - i : ℕ) : ℝ) = ((f.natDegree - i - 1 : ℕ) : ℝ) + 1 := by
        have : f.natDegree - i = (f.natDegree - i - 1) + 1 := by omega
        exact_mod_cast this
      have hge1 : (1 : ℝ) ≤ ((f.natDegree - i - 1 : ℕ) : ℝ) := by
        have : 1 ≤ f.natDegree - i - 1 := by omega
        exact_mod_cast this
      nlinarith
    have hpos : (0 : ℝ) < ((i + 1 : ℝ) * ((f.natDegree - i - 1 : ℕ) : ℝ)) := by
      have h1 : (1 : ℝ) ≤ ((f.natDegree - i - 1 : ℕ) : ℝ) := by
        have : 1 ≤ f.natDegree - i - 1 := by omega
        exact_mod_cast this
      positivity
    nlinarith
  · have hzero : f.coeff (i + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero, mul_zero]
    exact mul_self_nonneg _

/-- Any board whose rank sequence fails log-concavity has a non-real-rooted rank polynomial. -/
theorem not_splits_of_not_isLogConcave {B : Board} {M : ℕ}
    (hfail : ¬ IsLogConcave (rankCountList B M)) :
    ¬ (rankPolyReal B M).Splits := by
  intro hsp
  apply hfail
  intro i hi
  simp only [rankCountList, List.length_ofFn] at hi
  simp only [rankCountList, List.getElem_ofFn]
  have hlc := logConcave_of_splits_real hsp (fun j => by
    rw [coeff_rankPolyReal]; split_ifs <;> positivity) i
  rw [coeff_rankPolyReal, coeff_rankPolyReal, coeff_rankPolyReal] at hlc
  simp only [show i ≤ M by omega, show i + 1 ≤ M by omega, show i + 2 ≤ M by omega,
    ↓reduceIte] at hlc
  exact_mod_cast hlc

/-- `3 × 2` (`k = 1`) has rank polynomial `q² + q + 1`, which does not split over `ℝ`. -/
theorem rect_3x2_not_splits : ¬ (rankPolyReal (rectBoard 3 2) 2).Splits := by
  intro hsp
  have hpoly : rankPolyReal (rectBoard 3 2) 2 = Polynomial.X ^ 2 + Polynomial.X + 1 := by
    have hlist := rect_3x2_rankCountList
    have hr0 : tilingRankCount (rectBoard 3 2) 0 = 1 := by
      have := congrArg (fun l => l[0]?) hlist; simpa [rankCountList] using this
    have hr1 : tilingRankCount (rectBoard 3 2) 1 = 1 := by
      have := congrArg (fun l => l[1]?) hlist; simpa [rankCountList] using this
    have hr2 : tilingRankCount (rectBoard 3 2) 2 = 1 := by
      have := congrArg (fun l => l[2]?) hlist; simpa [rankCountList] using this
    unfold rankPolyReal
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hr0, hr1, hr2]
    simp; ring
  rw [hpoly] at hsp
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ).natDegree = 2 := by
    compute_degree!
  have hne : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ).roots ≠ 0 :=
    hsp.roots_ne_zero (by omega)
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have hzero : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ).eval x = 0 :=
    (Polynomial.mem_roots (by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [hdeg, Polynomial.natDegree_zero] at this
      omega)).mp hx
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hzero
  exact rect_3x2_no_real_roots x hzero

theorem rect_3x4_not_splits : ¬ (rankPolyReal (rectBoard 3 4) 6).Splits :=
  not_splits_of_not_isLogConcave rect_3x4_not_logConcave

theorem rect_3x6_not_splits : ¬ (rankPolyReal (rectBoard 3 6) 10).Splits :=
  not_splits_of_not_isLogConcave rect_3x6_not_logConcave

theorem rect_3x8_not_splits : ¬ (rankPolyReal (rectBoard 3 8) 14).Splits :=
  not_splits_of_not_isLogConcave rect_3x8_not_logConcave

/-- **Proposition 4(2) — Combined Width-3 Log-Concavity & Real-Rootedness Failure**:
Log-concavity fails on `3 × 2k` for `k ∈ {2, 3, 4}`, and real-rootedness fails for
every `k ∈ {1, 2, 3, 4}`. -/
theorem width3_small_failures :
    (∀ k ∈ ({2, 3, 4} : Finset ℕ),
      ¬ IsLogConcave (rankCountList (rectBoard 3 (2 * k)) (4 * k - 2))) ∧
    (∀ k ∈ ({1, 2, 3, 4} : Finset ℕ),
      ¬ (rankPolyReal (rectBoard 3 (2 * k)) (4 * k - 2)).Splits) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact rect_3x4_not_logConcave
    · exact rect_3x6_not_logConcave
    · exact rect_3x8_not_logConcave
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact rect_3x2_not_splits
    · exact rect_3x4_not_splits
    · exact rect_3x6_not_splits
    · exact rect_3x8_not_splits

/-! ## Part 3: Proposition 2 & Theorem 1 Completeness Theorems -/

/-- **Proposition 2(2) — Exact Characteristic Polynomial of `Tmat`**:
`Tmat.charpoly = (X - 1) * (X² - c X + 1) = X³ - [5] X² + [5] X - 1`. -/
theorem charpoly_Tmat :
    Tmat.charpoly =
      (Polynomial.X - 1) * (Polynomial.X ^ 2 - Polynomial.C cPoly * Polynomial.X + 1) := by
  have hdet_eq : Tmat.charpoly =
      Polynomial.X ^ 3 - Polynomial.C (Matrix.trace Tmat) * Polynomial.X ^ 2 +
      Polynomial.C ((Tmat 0 0 * Tmat 1 1 - Tmat 0 1 * Tmat 1 0) +
        (Tmat 0 0 * Tmat 2 2 - Tmat 0 2 * Tmat 2 0) +
        (Tmat 1 1 * Tmat 2 2 - Tmat 1 2 * Tmat 2 1)) * Polynomial.X -
      Polynomial.C (Matrix.det Tmat) := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three, Matrix.det_fin_three,
      Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diag_apply,
      ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_sub, map_add, map_sub, map_mul]
    ring
  rw [hdet_eq, trace_Tmat, principalMinors_Tmat, det_Tmat, blockPoly_two]
  simp only [map_add, map_one]
  ring

/-- **Proposition 2(3) — Cardinality of the Hexagon-Chain Poset `P_k`**:
`P_k = HexagonElem k` has `2 * (2 * k - 1)` elements, i.e., `4 * k - 2` for every `k ≥ 1`. -/
theorem card_hexagonElem (k : ℕ) : Fintype.card (HexagonElem k) = 2 * (2 * k - 1) := by
  have heq : HexagonElem k ≃ Fin (2 * k - 1) × Bool :=
    { toFun := fun x => (x.idx, x.top)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

theorem card_hexagonElem_of_pos {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (HexagonElem k) = 4 * k - 2 := by
  rw [card_hexagonElem]
  omega

/-- The order ideals `HexOrderIdeal k` form a distributive lattice under union and intersection. -/
instance instDistribLatticeHexOrderIdeal (k : ℕ) : DistribLattice (HexOrderIdeal k) where
  sup I J :=
    { elems := I.elems ∪ J.elems
      lower := fun x y hy hle => by
        rcases Finset.mem_union.mp hy with h | h
        · exact Finset.mem_union_left _ (I.lower x y h hle)
        · exact Finset.mem_union_right _ (J.lower x y h hle) }
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ h1 h2 := Finset.union_subset h1 h2
  inf I J :=
    { elems := I.elems ∩ J.elems
      lower := fun x y hy hle => by
        rcases Finset.mem_inter.mp hy with ⟨h1, h2⟩
        exact Finset.mem_inter.mpr ⟨I.lower x y h1 hle, J.lower x y h2 hle⟩ }
  inf_le_left _ _ := Finset.inter_subset_left
  inf_le_right _ _ := Finset.inter_subset_right
  le_inf _ _ _ h1 h2 := Finset.subset_inter h1 h2
  le_sup_inf I J K := by
    change (I.elems ∪ J.elems) ∩ (I.elems ∪ K.elems) ⊆ I.elems ∪ (J.elems ∩ K.elems)
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢
    tauto

/-- **Proposition 2(1) — Upward-Flip Reachability Equiv with Coordinate Order on `L_k`**:
For every `k ≥ 1` and tilings `T₁, T₂` of `3 × 2k`, `T₂` is reachable from `T₁` by upward
`2 × 2` flips if and only if `tilingToVec T₁ ≤ tilingToVec T₂` in the distributive lattice
`Width3Vec k` (and hence iff `vecToHexIdeal (tilingToVec T₁) ≤ vecToHexIdeal (tilingToVec T₂)`
in `J(P_k)`). -/
theorem width3_reachable_iff_le {k : ℕ} (hk : 1 ≤ k) (T₁ T₂ : Tiling (rectBoard 3 (2 * k))) :
    (∃ n : ℕ, UpFlipPath (rectBoard 3 (2 * k)) n T₁ T₂) ↔
      tilingToVec T₁ ≤ tilingToVec T₂ := by
  constructor
  · rintro ⟨n, hp⟩
    induction hp with
    | refl => exact le_rfl
    | step hstep _ ih =>
      exact le_trans (le_of_lt (Width3Vec.lt_of_unitStepUp ((upFlip_iff_unitStepUp _ _).mp hstep))) ih
  · intro hle
    have hsp := Width3Vec.exists_stepPath_of_le hk hle
    have hup := upFlipPath_of_stepPath hsp
    rw [vecToTiling_tilingToVec, vecToTiling_tilingToVec] at hup
    exact ⟨_, hup⟩

/-- **Theorem 1 — Explicit Centered Rank-Polynomial Identity**:
For every `k ≥ 1`, `S k = q^{-(2k-1)} ∑_{i=0}^{4k-2} r_i q^i`. -/
theorem S_eq_centered_rankPoly {k : ℕ} (hk : 1 ≤ k) :
    S k = qPow (-((2 * k - 1 : ℕ) : ℤ)) *
      ∑ i ∈ Finset.range (4 * k - 1),
        (tilingRankCount (rectBoard 3 (2 * k)) i : LPoly) * qPow (i : ℤ) := by
  apply LaurentPolynomial.ext
  intro s
  rw [coeff_qPow_mul, coeff_sum_LPoly]
  have hterm : ∀ i ∈ Finset.range (4 * k - 1),
      ((tilingRankCount (rectBoard 3 (2 * k)) i : LPoly) * qPow (i : ℤ)).coeff
        (s - -((2 * k - 1 : ℕ) : ℤ)) =
      if (i : ℤ) = s + ((2 * k - 1 : ℕ) : ℤ) then
        (tilingRankCount (rectBoard 3 (2 * k)) i : ℤ)
      else 0 := by
    intro i _
    rw [coeff_natCast_mul_LPoly, coeff_qPow]
    have heq : s - -((2 * k - 1 : ℕ) : ℤ) = s + ((2 * k - 1 : ℕ) : ℤ) := by ring
    rw [heq]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hs : -((2 * k - 1 : ℕ) : ℤ) ≤ s ∧ s ≤ ((2 * k - 1 : ℕ) : ℤ)
  · let r : ℕ := (s + ((2 * k - 1 : ℕ) : ℤ)).toNat
    have hr_lt : r < 4 * k - 1 := by omega
    have hr_eq : (r : ℤ) = s + ((2 * k - 1 : ℕ) : ℤ) := by omega
    rw [Finset.sum_eq_single r]
    · simp only [hr_eq, ↓reduceIte]
      have hrc := tilingRankCount_width3_eq_S_coeff hk r
      have harg : (r : ℤ) - ((2 * k - 1 : ℕ) : ℤ) = s := by omega
      rw [harg] at hrc
      exact hrc.symm
    · intro i _ hir
      have hne : (i : ℤ) ≠ s + ((2 * k - 1 : ℕ) : ℤ) := by omega
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hr_lt) hnot
  · have hsum0 : ∑ i ∈ Finset.range (4 * k - 1),
        (if (i : ℤ) = s + ((2 * k - 1 : ℕ) : ℤ) then
          (tilingRankCount (rectBoard 3 (2 * k)) i : ℤ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hilt : i < 4 * k - 1 := Finset.mem_range.mp hi
      have hne : (i : ℤ) ≠ s + ((2 * k - 1 : ℕ) : ℤ) := by omega
      simp [hne]
    rw [hsum0]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [S, coeff_sum_LPoly]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [coeff_qPow]
    have hbd := v.coordSum_bounds
    have hne : v.coordSum ≠ s := by omega
    simp [hne]

/-- **Theorem 1 — Transposed Width-3 Conjecture (`m × 3`)**:
Every `m × 3` rectangle with `m ≥ 1` and `Even (m * 3)` is rank-symmetric and rank-unimodal. -/
theorem width3_transposed_conjecture_holds (m : ℕ) (hm : 1 ≤ m) (heven : Even (m * 3)) :
    ∃ M : ℕ,
      (∀ r > M, tilingRankCount (rectBoard m 3) r = 0) ∧
      IsSymmetric (rankCountList (rectBoard m 3) M) ∧
      IsUnimodal (rankCountList (rectBoard m 3) M) := by
  have hm_even : Even m := by
    rcases heven with ⟨t, ht⟩
    refine ⟨m / 2, ?_⟩; omega
  rcases hm_even with ⟨k, rfl⟩
  have h2k : k + k = 2 * k := by omega
  rw [h2k] at hm ⊢
  have hk : 1 ≤ k := by omega
  have hzero : ∀ r > 4 * k - 2, tilingRankCount (rectBoard (2 * k) 3) r = 0 := by
    rcases tilingRankCount_rectBoard_transpose_uncond
        (hne := ⟨vecToTiling (Width3Vec.botVec k)⟩) with ⟨R, htop_3, _, hzero_2k, _⟩
    have hR_le : R ≤ 4 * k - 2 := by
      by_contra hgt
      have h0 := tilingRankCount_width3_eq_zero_of_gt hk (by omega : 4 * k - 2 < R)
      omega
    intro r hr
    exact hzero_2k r (by omega)
  exact ⟨4 * k - 2, hzero, width3_transposed_rank_symmetric hk, width3_transposed_rank_unimodal hk⟩

end DominoFlips
