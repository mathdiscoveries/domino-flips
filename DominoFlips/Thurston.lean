/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DominoFlips.Board

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.SplitIfs

/-!
# Universal Thurston Height Function and Unique Lowest Tiling for Young Diagrams

For any downward-closed (Young / Ferrers) finite board `B` (`IsYoungBoard B`, which includes
every rectangle `rectBoard m n` and every staircase shape `youngBoard parts`), we construct the
exact integer Thurston height function `thurstonHeight T i j` on corner vertices `(i, j) : ℕ × ℕ`
and prove unconditionally:

1. Exact vertical and horizontal edge-difference formulas (`thurstonHeight_succ_left`,
   `thurstonHeight_succ_right`).
2. Mod-4 congruence between any two tilings (`thurstonHeight_sub_eq_four_mul`) and exact boundary
   invariance (`thurstonHeight_eq_of_boundary`) via double counting of chessboard signs.
3. Injectivity of `thurstonHeight` (`eq_of_thurstonHeight_eq`).
4. Local-maximum down-flip lemma (`exists_downFlip_of_thurstonHeight_lt`): whenever
   `thurstonHeight T₁ i j < thurstonHeight T₂ i j` at some corner, `T₂` admits a down-flip.
5. **Main theorem (`young_unique_minimal_and_graded`)**: Every tileable Young diagram has a
   unique minimal tiling `T₀`, every tiling is reachable from `T₀` by a unique number of up-flips,
   and that up-flip rank equals `(T.psi - T₀.psi).toNat`.
6. Transpose rank reversal (`tilingRankCount_rectBoard_transpose`) through rank `M` for a
   tileable rectangle when each minimal tiling reaches a maximal tiling in `M` up-flips
   and that maximal tiling is reachable from every tiling.
-/

@[expose] public section

namespace DominoFlips

/-- Alternating integer sign `(-1)^n`: `1` if `n` is even, `-1` if `n` is odd. -/
def altSign (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1

theorem altSign_zero : altSign 0 = 1 := rfl

theorem altSign_succ (n : ℕ) : altSign (n + 1) = - altSign n := by
  unfold altSign
  omega

theorem altSign_eq_one_or_neg_one (n : ℕ) : altSign n = 1 ∨ altSign n = -1 := by
  unfold altSign
  split_ifs <;> simp

theorem altSign_eq_one_iff_isBlue (r c : ℕ) : altSign (r + c) = 1 ↔ isBlue r c = true := by
  unfold altSign
  rw [isBlue_iff]
  split_ifs with h <;> simp [h]

theorem altSign_eq_neg_one_iff_not_isBlue (r c : ℕ) :
    altSign (r + c) = -1 ↔ isBlue r c = false := by
  unfold altSign
  rw [isBlue_false_iff]
  split_ifs with h
  · simp; omega
  · simp; omega

/-- Indicator (`0` or `1`) for `Domino.horiz r c ∈ T.doms`. -/
def hasH {B : Board} (T : Tiling B) (r c : ℕ) : ℤ :=
  if Domino.horiz r c ∈ T.doms then 1 else 0

/-- Indicator for a horizontal domino crossing the vertical edge at column `j` in row `r`
(i.e. `Domino.horiz r (j - 1) ∈ T.doms` when `j ≥ 1`, and `0` when `j = 0`). -/
def hasHLeft {B : Board} (T : Tiling B) (r : ℕ) : ℕ → ℤ
  | 0 => 0
  | c + 1 => hasH T r c

/-- Indicator (`0` or `1`) for `Domino.vert r c ∈ T.doms`. -/
def hasV {B : Board} (T : Tiling B) (r c : ℕ) : ℤ :=
  if Domino.vert r c ∈ T.doms then 1 else 0

/-- Indicator for a vertical domino crossing the horizontal edge at row `i` in column `c`
(i.e. `Domino.vert (i - 1) c ∈ T.doms` when `i ≥ 1`, and `0` when `i = 0`). -/
def hasVBelow {B : Board} (T : Tiling B) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | r + 1, c => hasV T r c

theorem hasH_eq_zero_or_one {B : Board} (T : Tiling B) (r c : ℕ) :
    hasH T r c = 0 ∨ hasH T r c = 1 := by
  unfold hasH; split_ifs <;> simp

theorem hasHLeft_eq_zero_or_one {B : Board} (T : Tiling B) (r j : ℕ) :
    hasHLeft T r j = 0 ∨ hasHLeft T r j = 1 := by
  cases j with
  | zero => exact Or.inl rfl
  | succ c => exact hasH_eq_zero_or_one T r c

theorem hasV_eq_zero_or_one {B : Board} (T : Tiling B) (r c : ℕ) :
    hasV T r c = 0 ∨ hasV T r c = 1 := by
  unfold hasV; split_ifs <;> simp

theorem hasVBelow_eq_zero_or_one {B : Board} (T : Tiling B) (i c : ℕ) :
    hasVBelow T i c = 0 ∨ hasVBelow T i c = 1 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ r => exact hasV_eq_zero_or_one T r c

/-- Any cell `(r, c) ∈ B` is covered by exactly one of the up to four incident dominoes. -/
theorem cover_indicator_sum {B : Board} (T : Tiling B) {r c : ℕ} (hrc : (r, c) ∈ B) :
    hasH T r c + hasHLeft T r c + hasV T r c + hasVBelow T r c = 1 := by
  rcases T.exists_unique_cover hrc with ⟨d, ⟨hdT, hmem⟩, huniq⟩
  have h1 : ∀ d' : Domino, (r, c) ∈ d'.cells → (d' ∈ T.doms ↔ d' = d) := by
    intro d' hp'
    constructor
    · intro hd'T; exact huniq d' ⟨hd'T, hp'⟩
    · rintro rfl; exact hdT
  have hH : hasH T r c = if Domino.horiz r c = d then 1 else 0 := by
    simp only [hasH, h1 (Domino.horiz r c) (by simp [Domino.cells])]
  have hV : hasV T r c = if Domino.vert r c = d then 1 else 0 := by
    simp only [hasV, h1 (Domino.vert r c) (by simp [Domino.cells])]
  have hHL : hasHLeft T r c = match c with
      | 0 => 0
      | c' + 1 => if Domino.horiz r c' = d then 1 else 0 := by
    cases c with
    | zero => rfl
    | succ c' =>
      simp only [hasHLeft, hasH, h1 (Domino.horiz r c') (by simp [Domino.cells])]
  have hVB : hasVBelow T r c = match r with
      | 0 => 0
      | r' + 1 => if Domino.vert r' c = d then 1 else 0 := by
    cases r with
    | zero => rfl
    | succ r' =>
      simp only [hasVBelow, hasV, h1 (Domino.vert r' c) (by simp [Domino.cells])]
  rw [hH, hV, hHL, hVB]
  cases d with
  | horiz r' c' =>
    rw [Domino.mem_cells_horiz] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases c with
      | zero => cases r <;> simp
      | succ c₀ =>
        have hne : Domino.horiz r c₀ ≠ Domino.horiz r (c₀ + 1) := by simp
        cases r <;> simp [hne]
    · cases r <;> simp
  | vert r' c' =>
    rw [Domino.mem_cells_vert] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases r with
      | zero => cases c <;> simp
      | succ r₀ =>
        have hne : Domino.vert r₀ c ≠ Domino.vert (r₀ + 1) c := by simp
        cases c <;> simp [hne]
    · cases c <;> simp

/-- Base height along the bottom boundary `(0, 0) → (0, j)`. -/
def baseHoriz (j : ℕ) : ℤ := ∑ c ∈ Finset.range j, altSign c

/-- Explicit Thurston height function on corner vertices `(i, j) : ℕ × ℕ` of a tiling `T`,
defined by integrating along `(0, 0) → (0, j) → (i, j)`. -/
def thurstonHeight {B : Board} (T : Tiling B) (i j : ℕ) : ℤ :=
  baseHoriz j + ∑ r ∈ Finset.range i, (- altSign (r + j)) * (1 - 4 * hasHLeft T r j)

theorem thurstonHeight_succ_left {B : Board} (T : Tiling B) (i j : ℕ) :
    thurstonHeight T (i + 1) j - thurstonHeight T i j =
      (- altSign (i + j)) * (1 - 4 * hasHLeft T i j) := by
  unfold thurstonHeight
  rw [Finset.sum_range_succ]
  ring

theorem thurstonHeight_succ_right {B : Board} (hY : IsYoungBoard B) (T : Tiling B)
    (i j : ℕ) (hi : i = 0 ∨ (i - 1, j) ∈ B) :
    thurstonHeight T i (j + 1) - thurstonHeight T i j =
      altSign (i + j) * (1 - 4 * hasVBelow T i j) := by
  induction i with
  | zero =>
    unfold thurstonHeight baseHoriz
    rw [Finset.sum_range_succ]
    simp [hasVBelow]
  | succ r ih =>
    have hrj : (r, j) ∈ B := by
      rcases hi with h | h
      · exact absurd h (Nat.succ_ne_zero r)
      · simpa using h
    have hi' : r = 0 ∨ (r - 1, j) ∈ B := by
      cases r with
      | zero => exact Or.inl rfl
      | succ r' => exact Or.inr (hY (r' + 1) j r' j hrj (Nat.le_succ r') le_rfl)
    have hIH := ih hi'
    have hL1 := thurstonHeight_succ_left T r (j + 1)
    have hL0 := thurstonHeight_succ_left T r j
    have hcov := cover_indicator_sum T hrj
    have hs1 : altSign (r + (j + 1)) = - altSign (r + j) := by
      rw [← Nat.add_assoc]; exact altSign_succ (r + j)
    have hs2 : altSign (r + 1 + j) = - altSign (r + j) := by
      rw [Nat.add_right_comm]; exact altSign_succ (r + j)
    have hHL1 : hasHLeft T r (j + 1) = hasH T r j := rfl
    have hVB1 : hasVBelow T (r + 1) j = hasV T r j := rfl
    rw [hHL1, hs1] at hL1
    rw [hVB1, hs2]
    have hsub : hasH T r j + hasHLeft T r j = 1 - hasV T r j - hasVBelow T r j := by linarith
    have hcomb : thurstonHeight T (r + 1) (j + 1) - thurstonHeight T (r + 1) j =
        (thurstonHeight T r (j + 1) - thurstonHeight T r j) +
        (thurstonHeight T (r + 1) (j + 1) - thurstonHeight T r (j + 1)) -
        (thurstonHeight T (r + 1) j - thurstonHeight T r j) := by ring
    rw [hcomb, hIH, hL1, hL0]
    calc
      altSign (r + j) * (1 - 4 * hasVBelow T r j) +
          - -altSign (r + j) * (1 - 4 * hasH T r j) -
          -altSign (r + j) * (1 - 4 * hasHLeft T r j)
        = altSign (r + j) * (3 - 4 * hasVBelow T r j - 4 * (hasH T r j + hasHLeft T r j)) := by ring
      _ = altSign (r + j) * (3 - 4 * hasVBelow T r j - 4 * (1 - hasV T r j - hasVBelow T r j)) := by
          rw [hsub]
      _ = -altSign (r + j) * (1 - 4 * hasV T r j) := by ring

theorem thurstonHeight_sub_eq_four_mul {B : Board} (T₁ T₂ : Tiling B) (i j : ℕ) :
    thurstonHeight T₂ i j - thurstonHeight T₁ i j =
      4 * ∑ r ∈ Finset.range i, altSign (r + j) * (hasHLeft T₂ r j - hasHLeft T₁ r j) := by
  unfold thurstonHeight
  have h1 : (baseHoriz j + ∑ r ∈ Finset.range i, (- altSign (r + j)) * (1 - 4 * hasHLeft T₂ r j)) -
      (baseHoriz j + ∑ r ∈ Finset.range i, (- altSign (r + j)) * (1 - 4 * hasHLeft T₁ r j)) =
      ∑ r ∈ Finset.range i,
        ((- altSign (r + j)) * (1 - 4 * hasHLeft T₂ r j) -
         (- altSign (r + j)) * (1 - 4 * hasHLeft T₁ r j)) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- Double counting on the region `R = {(r, c) ∈ B | r < i ∧ j ≤ c}`: whenever `(i, j) ∉ B`
on a Young diagram, the signed sum of horizontal dominoes crossing `x = j` below `y = i`
equals the total chessboard sign of `R`, independent of the tiling `T`. -/
theorem sum_hasHLeft_eq_region_sign {B : Board} (hY : IsYoungBoard B) (T : Tiling B)
    {i j : ℕ} (hnot : (i, j) ∉ B) :
    ∑ r ∈ Finset.range i, altSign (r + j) * hasHLeft T r j =
      ∑ p ∈ B.filter (fun p => p.1 < i ∧ j ≤ p.2), altSign (p.1 + p.2) := by
  let R : Finset (ℕ × ℕ) := B.filter (fun p => p.1 < i ∧ j ≤ p.2)
  have hR_eq : R = T.doms.biUnion (fun d => d.cells.filter (fun p => p.1 < i ∧ j ≤ p.2)) := by
    ext p
    simp only [R, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hpB, hcond⟩
      rcases T.exists_unique_cover hpB with ⟨d, ⟨hdT, hpd⟩, _⟩
      exact ⟨d, hdT, hpd, hcond⟩
    · rintro ⟨d, hdT, hpd, hcond⟩
      exact ⟨T.subset_board d hdT hpd, hcond⟩
  have hdisj : (T.doms : Set Domino).PairwiseDisjoint
      (fun d => d.cells.filter (fun p => p.1 < i ∧ j ≤ p.2)) := by
    intro d₁ hd₁ d₂ hd₂ hne
    exact (T.pairwise_disjoint hd₁ hd₂ hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsumR : ∑ p ∈ R, altSign (p.1 + p.2) =
      ∑ d ∈ T.doms, ∑ p ∈ d.cells.filter (fun p => p.1 < i ∧ j ≤ p.2), altSign (p.1 + p.2) := by
    rw [hR_eq, Finset.sum_biUnion hdisj]
  have hdom : ∀ d ∈ T.doms,
      (∑ p ∈ d.cells.filter (fun p => p.1 < i ∧ j ≤ p.2), altSign (p.1 + p.2)) =
      match d with
      | Domino.horiz r c => if r < i ∧ c + 1 = j then altSign (r + j) else 0
      | Domino.vert _ _ => 0 := by
    intro d hdT
    cases d with
    | vert r c =>
      dsimp only
      have hne : (r, c) ≠ (r + 1, c) := by simp
      by_cases hc : j ≤ c
      · by_cases hr1 : r + 1 < i
        · have hr0 : r < i := by omega
          have hfilt : (Domino.vert r c).cells.filter (fun p => p.1 < i ∧ j ≤ p.2) =
              {(r, c), (r + 1, c)} := by
            ext p; simp only [Domino.cells, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · exact And.left
            · rintro (rfl | rfl) <;> exact ⟨by simp, by omega, hc⟩
          rw [hfilt, Finset.sum_pair hne]
          dsimp only
          have hs : altSign (r + 1 + c) = - altSign (r + c) := by
            rw [Nat.add_right_comm]; exact altSign_succ (r + c)
          omega
        · by_cases hr0 : r < i
          · exfalso
            have hi_eq : r + 1 = i := by omega
            have hmemB : (i, c) ∈ B := hi_eq ▸ T.subset_board (Domino.vert r c) hdT
              (by simp [Domino.cells])
            exact hnot (hY i c i j hmemB le_rfl hc)
          · have hfilt : (Domino.vert r c).cells.filter (fun p => p.1 < i ∧ j ≤ p.2) = ∅ := by
              ext p; simp only [Domino.cells, Finset.mem_filter, Finset.mem_insert,
                Finset.mem_singleton, Finset.notMem_empty, iff_false]
              rintro ⟨rfl | rfl, h1, _⟩ <;> omega
            rw [hfilt, Finset.sum_empty]
      · have hfilt : (Domino.vert r c).cells.filter (fun p => p.1 < i ∧ j ≤ p.2) = ∅ := by
          ext p; simp only [Domino.cells, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl | rfl, _, h2⟩ <;> exact hc h2
        rw [hfilt, Finset.sum_empty]
    | horiz r c =>
      dsimp only
      have hne : (r, c) ≠ (r, c + 1) := by simp
      by_cases hr : r < i
      · by_cases hc : j ≤ c
        · have hnotEq : ¬ (r < i ∧ c + 1 = j) := by omega
          simp only [hnotEq, ↓reduceIte]
          have hfilt : (Domino.horiz r c).cells.filter (fun p => p.1 < i ∧ j ≤ p.2) =
              {(r, c), (r, c + 1)} := by
            ext p; simp only [Domino.cells, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · exact And.left
            · rintro (rfl | rfl) <;> exact ⟨by simp, hr, by omega⟩
          rw [hfilt, Finset.sum_pair hne]
          dsimp only
          have hs : altSign (r + (c + 1)) = - altSign (r + c) := by
            rw [← Nat.add_assoc]; exact altSign_succ (r + c)
          omega
        · by_cases hc1 : c + 1 = j
          · have hcond : r < i ∧ c + 1 = j := ⟨hr, hc1⟩
            simp only [hcond, and_self, ↓reduceIte]
            have hfilt : (Domino.horiz r c).cells.filter (fun p => p.1 < i ∧ j ≤ p.2) =
                {(r, c + 1)} := by
              ext p; simp only [Domino.cells, Finset.mem_filter, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, _, h2⟩
                · exact absurd h2 hc
                · rfl
              · rintro rfl
                exact ⟨Or.inr rfl, hr, by omega⟩
            rw [hfilt, Finset.sum_singleton, hc1]
          · have hnotEq : ¬ (r < i ∧ c + 1 = j) := fun h => hc1 h.2
            simp only [hnotEq, ↓reduceIte]
            have hfilt : (Domino.horiz r c).cells.filter (fun p => p.1 < i ∧ j ≤ p.2) = ∅ := by
              ext p; simp only [Domino.cells, Finset.mem_filter, Finset.mem_insert,
                Finset.mem_singleton, Finset.notMem_empty, iff_false]
              rintro ⟨rfl | rfl, _, h2⟩ <;> omega
            rw [hfilt, Finset.sum_empty]
      · have hnotEq : ¬ (r < i ∧ c + 1 = j) := fun h => hr h.1
        simp only [hnotEq, ↓reduceIte]
        have hfilt : (Domino.horiz r c).cells.filter (fun p => p.1 < i ∧ j ≤ p.2) = ∅ := by
          ext p; simp only [Domino.cells, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl | rfl, h1, _⟩ <;> exact hr h1
        rw [hfilt, Finset.sum_empty]
  rw [hsumR, Finset.sum_congr rfl hdom]
  cases j with
  | zero =>
    simp only [hasHLeft, mul_zero, Finset.sum_const_zero]
    symm
    refine Finset.sum_eq_zero fun d _ => ?_
    cases d with
    | vert _ _ => rfl
    | horiz r c => simp
  | succ j' =>
    have hrhs : ∑ d ∈ T.doms,
        (match d with
        | Domino.horiz r c => if r < i ∧ c + 1 = j' + 1 then altSign (r + (j' + 1)) else 0
        | Domino.vert _ _ => 0) =
        ∑ r ∈ Finset.range i, altSign (r + (j' + 1)) * hasH T r j' := by
      have h1 : ∀ r ∈ Finset.range i,
          altSign (r + (j' + 1)) * hasH T r j' =
          if Domino.horiz r j' ∈ T.doms then altSign (r + (j' + 1)) else 0 := by
        intro r _
        unfold hasH; split_ifs <;> ring
      rw [Finset.sum_congr rfl h1]
      rw [← Finset.sum_filter]
      let f : ℕ → Domino := fun r => Domino.horiz r j'
      have hfinj : Function.Injective f := by intro a b hab; cases hab; rfl
      rw [show ∑ r ∈ (Finset.range i).filter (fun r => Domino.horiz r j' ∈ T.doms),
            altSign (r + (j' + 1)) =
          ∑ d ∈ ((Finset.range i).filter (fun r => Domino.horiz r j' ∈ T.doms)).image f,
            (match d with
            | Domino.horiz r c => if r < i ∧ c + 1 = j' + 1 then altSign (r + (j' + 1)) else 0
            | Domino.vert _ _ => 0) by
        rw [Finset.sum_image (fun a _ b _ hab => hfinj hab)]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr' : r < i := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        simp [f, hr']]
      symm
      refine Finset.sum_subset ?_ ?_
      · intro d hd
        rcases Finset.mem_image.mp hd with ⟨r, hr, rfl⟩
        exact (Finset.mem_filter.mp hr).2
      · intro d hdT hdNot
        cases d with
        | vert _ _ => rfl
        | horiz r c =>
          dsimp only
          split_ifs with hc
          · exfalso
            apply hdNot
            rw [Finset.mem_image]
            have hce : c = j' := by omega
            subst hce
            exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc.1, hdT⟩, rfl⟩
          · rfl
    exact hrhs.symm

/-- On any Young diagram, two tilings have the exact same Thurston height on the entire
boundary and exterior (`i = 0 ∨ j = 0 ∨ (i, j) ∉ B`). -/
theorem thurstonHeight_eq_of_boundary {B : Board} (hY : IsYoungBoard B) (T₁ T₂ : Tiling B)
    {i j : ℕ} (hb : i = 0 ∨ j = 0 ∨ (i, j) ∉ B) :
    thurstonHeight T₂ i j = thurstonHeight T₁ i j := by
  have hsub := thurstonHeight_sub_eq_four_mul T₁ T₂ i j
  suffices h0 : ∑ r ∈ Finset.range i, altSign (r + j) * (hasHLeft T₂ r j - hasHLeft T₁ r j) = 0 by
    linarith
  rcases hb with rfl | rfl | hnot
  · simp
  · simp [hasHLeft]
  · have hsplit :
        ∑ r ∈ Finset.range i, altSign (r + j) * (hasHLeft T₂ r j - hasHLeft T₁ r j) =
        (∑ r ∈ Finset.range i, altSign (r + j) * hasHLeft T₂ r j) -
        (∑ r ∈ Finset.range i, altSign (r + j) * hasHLeft T₁ r j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsplit, sum_hasHLeft_eq_region_sign hY T₂ hnot, sum_hasHLeft_eq_region_sign hY T₁ hnot,
      sub_self]

/-- Two tilings of a Young diagram with equal Thurston height everywhere are equal. -/
theorem eq_of_thurstonHeight_eq {B : Board} (hY : IsYoungBoard B) {T₁ T₂ : Tiling B}
    (h : ∀ i j, thurstonHeight T₁ i j = thurstonHeight T₂ i j) : T₁ = T₂ := by
  ext d
  cases d with
  | horiz r c =>
    have h1 := thurstonHeight_succ_left T₁ r (c + 1)
    have h2 := thurstonHeight_succ_left T₂ r (c + 1)
    rw [h (r + 1) (c + 1), h r (c + 1)] at h1
    have hs : altSign (r + (c + 1)) ≠ 0 := by
      rcases altSign_eq_one_or_neg_one (r + (c + 1)) with h' | h' <;> omega
    have hEq : hasH T₁ r c = hasH T₂ r c := by
      have : (- altSign (r + (c + 1))) * (1 - 4 * hasH T₁ r c) =
             (- altSign (r + (c + 1))) * (1 - 4 * hasH T₂ r c) := by
        simpa [hasHLeft] using h1.symm.trans h2
      have hmul := mul_left_cancel₀ (neg_ne_zero.mpr hs) this
      linarith
    unfold hasH at hEq
    split_ifs at hEq with a b <;> simp_all
  | vert r c =>
    by_cases hrc : (r, c) ∈ B
    · have h1 := thurstonHeight_succ_right hY T₁ (r + 1) c (Or.inr hrc)
      have h2 := thurstonHeight_succ_right hY T₂ (r + 1) c (Or.inr hrc)
      rw [h (r + 1) (c + 1), h (r + 1) c] at h1
      have hs : altSign (r + 1 + c) ≠ 0 := by
        rcases altSign_eq_one_or_neg_one (r + 1 + c) with h' | h' <;> omega
      have hEq : hasV T₁ r c = hasV T₂ r c := by
        have : altSign (r + 1 + c) * (1 - 4 * hasV T₁ r c) =
               altSign (r + 1 + c) * (1 - 4 * hasV T₂ r c) := by
          simpa [hasVBelow] using h1.symm.trans h2
        have hmul := mul_left_cancel₀ hs this
        linarith
      unfold hasV at hEq
      split_ifs at hEq with a b <;> simp_all
    · constructor
      · intro hmem
        exact absurd (T₁.subset_board _ hmem (by simp [Domino.cells])) hrc
      · intro hmem
        exact absurd (T₂.subset_board _ hmem (by simp [Domino.cells])) hrc

/-- **Local-Maximum Down-Flip Lemma for the Thurston Height Function**:
If `T₁` and `T₂` are tilings of a Young diagram `B` and `thurstonHeight T₁ i j < thurstonHeight T₂ i j`
at some corner `(i, j)`, then `T₂` admits a downward `2 × 2` flip. -/
theorem exists_downFlip_of_thurstonHeight_lt {B : Board} (hY : IsYoungBoard B)
    {T₁ T₂ : Tiling B} (hlt : ∃ i j, thurstonHeight T₁ i j < thurstonHeight T₂ i j) :
    ∃ T' : Tiling B, UpFlip B T' T₂ := by
  let S : Finset (ℕ × ℕ) := B.filter fun p => thurstonHeight T₁ p.1 p.2 < thurstonHeight T₂ p.1 p.2
  have hSne : S.Nonempty := by
    rcases hlt with ⟨i, j, hij⟩
    have hmem : (i, j) ∈ B := by
      by_contra hnot
      have heq := thurstonHeight_eq_of_boundary hY T₁ T₂ (i := i) (j := j) (Or.inr (Or.inr hnot))
      omega
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨hmem, hij⟩⟩
  obtain ⟨⟨i, j⟩, hmemS, hmax⟩ :=
    Finset.exists_max_image S (fun p => thurstonHeight T₂ p.1 p.2) hSne
  have hmemB : (i, j) ∈ B := (Finset.mem_filter.mp hmemS).1
  have hij_lt : thurstonHeight T₁ i j < thurstonHeight T₂ i j := (Finset.mem_filter.mp hmemS).2
  have hi_pos : 1 ≤ i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    have heq := thurstonHeight_eq_of_boundary hY T₁ T₂ (i := i) (j := j) (Or.inl hi0)
    omega
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    have heq := thurstonHeight_eq_of_boundary hY T₁ T₂ (i := i) (j := j) (Or.inr (Or.inl hj0))
    omega
  obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, j = c + 1 := ⟨j - 1, by omega⟩
  have hgap4 : thurstonHeight T₁ (r + 1) (c + 1) + 4 ≤ thurstonHeight T₂ (r + 1) (c + 1) := by
    have h4 := thurstonHeight_sub_eq_four_mul T₁ T₂ (r + 1) (c + 1)
    omega
  have hnbr_lt : ∀ i' j' : ℕ,
      (thurstonHeight T₁ i' j' - thurstonHeight T₁ (r + 1) (c + 1) ≤ 3) →
      (thurstonHeight T₂ i' j' ≠ thurstonHeight T₂ (r + 1) (c + 1)) →
      thurstonHeight T₂ i' j' < thurstonHeight T₂ (r + 1) (c + 1) := by
    intro i' j' hstep1 hne2
    by_contra hge
    have hgt2 : thurstonHeight T₂ (r + 1) (c + 1) < thurstonHeight T₂ i' j' := by omega
    have hlt12' : thurstonHeight T₁ i' j' < thurstonHeight T₂ i' j' := by omega
    have hmemB' : (i', j') ∈ B := by
      by_contra hnot
      have heq := thurstonHeight_eq_of_boundary hY T₁ T₂ (i := i') (j := j') (Or.inr (Or.inr hnot))
      omega
    have hmemS' : (i', j') ∈ S := Finset.mem_filter.mpr ⟨hmemB', hlt12'⟩
    have hle := hmax (i', j') hmemS'
    dsimp only at hle
    omega
  have hr_c1_B : (r, c + 1) ∈ B := hY (r + 1) (c + 1) r (c + 1) hmemB (Nat.le_succ r) le_rfl
  have hr_c_B : (r, c) ∈ B := hY (r + 1) (c + 1) r c hmemB (Nat.le_succ r) (Nat.le_succ c)
  have hUp1 := thurstonHeight_succ_left T₁ (r + 1) (c + 1)
  have hUp2 := thurstonHeight_succ_left T₂ (r + 1) (c + 1)
  have hDn1 := thurstonHeight_succ_left T₁ r (c + 1)
  have hDn2 := thurstonHeight_succ_left T₂ r (c + 1)
  have hRt1 := thurstonHeight_succ_right hY T₁ (r + 1) (c + 1) (Or.inr hr_c1_B)
  have hRt2 := thurstonHeight_succ_right hY T₂ (r + 1) (c + 1) (Or.inr hr_c1_B)
  have hLt1 := thurstonHeight_succ_right hY T₁ (r + 1) c (Or.inr hr_c_B)
  have hLt2 := thurstonHeight_succ_right hY T₂ (r + 1) c (Or.inr hr_c_B)
  have hs_r1c1 : altSign (r + 1 + (c + 1)) = altSign (r + c) := by
    have : r + 1 + (c + 1) = (r + c) + 1 + 1 := by omega
    rw [this, altSign_succ, altSign_succ, neg_neg]
  have hs_rc1 : altSign (r + (c + 1)) = - altSign (r + c) := by
    rw [← Nat.add_assoc]; exact altSign_succ (r + c)
  have hs_r1c : altSign (r + 1 + c) = - altSign (r + c) := by
    rw [Nat.add_right_comm]; exact altSign_succ (r + c)
  simp only [hasHLeft, hasVBelow] at hUp1 hUp2 hDn1 hDn2 hRt1 hRt2 hLt1 hLt2
  rw [hs_r1c1] at hUp1 hUp2 hRt1 hRt2
  rw [hs_rc1] at hDn1 hDn2
  rw [hs_r1c] at hLt1 hLt2
  have hUp_lt : thurstonHeight T₂ (r + 2) (c + 1) < thurstonHeight T₂ (r + 1) (c + 1) := by
    apply hnbr_lt
    · rcases altSign_eq_one_or_neg_one (r + c) with hs | hs <;>
      rcases hasH_eq_zero_or_one T₁ (r + 1) c with hh | hh <;>
      rw [hs, hh] at hUp1 <;> linarith
    · rcases altSign_eq_one_or_neg_one (r + c) with hs | hs <;>
      rcases hasH_eq_zero_or_one T₂ (r + 1) c with hh | hh <;>
      rw [hs, hh] at hUp2 <;> intro heq <;> linarith
  have hDn_lt : thurstonHeight T₂ r (c + 1) < thurstonHeight T₂ (r + 1) (c + 1) := by
    apply hnbr_lt
    · rcases altSign_eq_one_or_neg_one (r + c) with hs | hs <;>
      rcases hasH_eq_zero_or_one T₁ r c with hh | hh <;>
      rw [hs, hh] at hDn1 <;> linarith
    · rcases altSign_eq_one_or_neg_one (r + c) with hs | hs <;>
      rcases hasH_eq_zero_or_one T₂ r c with hh | hh <;>
      rw [hs, hh] at hDn2 <;> intro heq <;> linarith
  have hRt_lt : thurstonHeight T₂ (r + 1) (c + 2) < thurstonHeight T₂ (r + 1) (c + 1) := by
    apply hnbr_lt
    · rcases altSign_eq_one_or_neg_one (r + c) with hs | hs <;>
      rcases hasV_eq_zero_or_one T₁ r (c + 1) with hv | hv <;>
      rw [hs, hv] at hRt1 <;> linarith
    · rcases altSign_eq_one_or_neg_one (r + c) with hs | hs <;>
      rcases hasV_eq_zero_or_one T₂ r (c + 1) with hv | hv <;>
      rw [hs, hv] at hRt2 <;> intro heq <;> linarith
  have hLt_lt : thurstonHeight T₂ (r + 1) c < thurstonHeight T₂ (r + 1) (c + 1) := by
    apply hnbr_lt
    · rcases altSign_eq_one_or_neg_one (r + c) with hs | hs <;>
      rcases hasV_eq_zero_or_one T₁ r c with hv | hv <;>
      rw [hs, hv] at hLt1 <;> linarith
    · rcases altSign_eq_one_or_neg_one (r + c) with hs | hs <;>
      rcases hasV_eq_zero_or_one T₂ r c with hv | hv <;>
      rw [hs, hv] at hLt2 <;> intro heq <;> linarith
  rcases altSign_eq_one_or_neg_one (r + c) with hs | hs
  · have hblue : isBlue r c = true := (altSign_eq_one_iff_isBlue r c).mp hs
    have hv1 : hasV T₂ r (c + 1) = 1 := by
      rw [hs] at hRt2
      rcases hasV_eq_zero_or_one T₂ r (c + 1) with h | h <;> linarith
    have hv0 : hasV T₂ r c = 1 := by
      rw [hs] at hLt2
      rcases hasV_eq_zero_or_one T₂ r c with h | h <;> linarith
    have hsubV : vPair r c ⊆ T₂.doms := by
      intro d hd
      simp only [vPair, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · unfold hasV at hv0; split_ifs at hv0 with h; exact h; omega
      · unfold hasV at hv1; split_ifs at hv1 with h; exact h; omega
    let T' : Tiling B := T₂.flipVtoH r c hsubV
    refine ⟨T', r, c, ?_⟩
    unfold UpFlipAt
    simp only [hblue, ↓reduceIte]
    have hdisj := disjoint_sdiff_hPair T₂ hsubV
    refine ⟨Finset.subset_union_right, ?_⟩
    change T₂.doms = (((T₂.doms \ vPair r c) ∪ hPair r c) \ hPair r c) ∪ vPair r c
    rw [Finset.union_sdiff_cancel_right hdisj, Finset.sdiff_union_of_subset hsubV]
  · have hwhite : isBlue r c = false := (altSign_eq_neg_one_iff_not_isBlue r c).mp hs
    have hh1 : hasH T₂ (r + 1) c = 1 := by
      rw [hs] at hUp2
      rcases hasH_eq_zero_or_one T₂ (r + 1) c with h | h <;> linarith
    have hh0 : hasH T₂ r c = 1 := by
      rw [hs] at hDn2
      rcases hasH_eq_zero_or_one T₂ r c with h | h <;> linarith
    have hsubH : hPair r c ⊆ T₂.doms := by
      intro d hd
      simp only [hPair, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · unfold hasH at hh0; split_ifs at hh0 with h; exact h; omega
      · unfold hasH at hh1; split_ifs at hh1 with h; exact h; omega
    let T' : Tiling B := T₂.flipHtoV r c hsubH
    refine ⟨T', r, c, ?_⟩
    unfold UpFlipAt
    simp only [hwhite, Bool.false_eq_true, ↓reduceIte]
    have hdisj := disjoint_sdiff_vPair T₂ hsubH
    refine ⟨Finset.subset_union_right, ?_⟩
    change T₂.doms = (((T₂.doms \ hPair r c) ∪ vPair r c) \ vPair r c) ∪ hPair r c
    rw [Finset.union_sdiff_cancel_right hdisj, Finset.sdiff_union_of_subset hsubH]

/-- **Universal Unique-Minimal & Graded Flip-Lattice Theorem for Young Diagrams**:
Every tileable Young diagram `B` (including tileable rectangles and tileable
staircase boards `youngBoard parts` with weakly decreasing row lengths) has a unique minimal
tiling `T₀`. Every tiling `T` is
reachable from `T₀` by a unique number of up-flips, and that up-flip rank equals
`(T.psi - T₀.psi).toNat`. -/
theorem young_unique_minimal_and_graded {B : Board} (hY : IsYoungBoard B)
    (hne : Nonempty (Tiling B)) :
    ∃ T₀ : Tiling B,
      IsMinimalTiling B T₀ ∧
      (∀ T : Tiling B, IsMinimalTiling B T ↔ T = T₀) ∧
      (∀ T : Tiling B, ∃! n : ℕ, UpFlipPath B n T₀ T) ∧
      (∀ T : Tiling B, UpFlipPath B (T.psi - T₀.psi).toNat T₀ T ∧ T₀.psi ≤ T.psi) := by
  have huniv_ne : (Finset.univ : Finset (Tiling B)).Nonempty := by
    rcases hne with ⟨T⟩
    exact ⟨T, Finset.mem_univ T⟩
  obtain ⟨T₀, _, hT₀_min_psi⟩ := Finset.exists_min_image Finset.univ Tiling.psi huniv_ne
  have hT₀_min : IsMinimalTiling B T₀ := by
    intro T' hstep
    have hpsi := upFlip_psi hstep
    have hle := hT₀_min_psi T' (Finset.mem_univ T')
    omega
  have hdown : ∀ T : Tiling B, T ≠ T₀ → ∃ T' : Tiling B, UpFlip B T' T := by
    intro T hneT
    have hnot_gt : ∀ i j, thurstonHeight T₀ i j ≤ thurstonHeight T i j := by
      intro i j
      by_contra hlt
      push Not at hlt
      rcases exists_downFlip_of_thurstonHeight_lt hY ⟨i, j, hlt⟩ with ⟨T', hstep⟩
      exact hT₀_min T' hstep
    have hex_lt : ∃ i j, thurstonHeight T₀ i j < thurstonHeight T i j := by
      by_contra hall
      push Not at hall
      exact hneT (eq_of_thurstonHeight_eq hY fun i j => le_antisymm (hall i j) (hnot_gt i j))
    exact exists_downFlip_of_thurstonHeight_lt hY hex_lt
  exact ⟨T₀, reachable_of_unique_minimal T₀ hdown⟩

/-- On any tileable Young diagram `B` with unique minimal tiling `T₀`, the flip-graph rank count
`tilingRankCount B k` equals the number of tilings with `psi T = T₀.psi + k`. -/
theorem tilingRankCount_eq_card_psi {B : Board} (hY : IsYoungBoard B) {T₀ : Tiling B}
    (hT₀ : IsMinimalTiling B T₀) (k : ℕ) :
    tilingRankCount B k =
      (Finset.univ.filter fun T : Tiling B => T.psi = T₀.psi + (k : ℤ)).card := by
  classical
  rcases young_unique_minimal_and_graded hY ⟨T₀⟩ with ⟨T₁, _, huniq, _, hpsi⟩
  have hEq : T₀ = T₁ := (huniq T₀).mp hT₀
  subst hEq
  rw [tilingRankCount_eq_rankCountFrom huniq]
  unfold rankCountFrom
  congr 1
  ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hpath
    exact upFlipPath_psi hpath
  · intro hval
    rcases hpsi T with ⟨hpath, hle⟩
    have hk : (T.psi - T₀.psi).toNat = k := by omega
    exact hk ▸ hpath

/-- For any tileable Young diagram `B`, the sum of `tilingRankCount B k` over all ranks up to
`maxRank` (whenever every tiling has rank `≤ maxRank`) equals `Fintype.card (Tiling B)`. -/
theorem sum_tilingRankCount_eq_card {B : Board} (hY : IsYoungBoard B) {T₀ : Tiling B}
    (hT₀ : IsMinimalTiling B T₀) {maxRank : ℕ}
    (hbound : ∀ T : Tiling B, T.psi ≤ T₀.psi + (maxRank : ℤ)) :
    ∑ k ∈ Finset.range (maxRank + 1), tilingRankCount B k = Fintype.card (Tiling B) := by
  classical
  rcases young_unique_minimal_and_graded hY ⟨T₀⟩ with ⟨T₁, _, huniq, _, hpsi⟩
  have hEq : T₀ = T₁ := (huniq T₀).mp hT₀
  subst hEq
  have hcongr : ∀ k ∈ Finset.range (maxRank + 1),
      tilingRankCount B k =
      (Finset.univ.filter fun T : Tiling B => (T.psi - T₀.psi).toNat = k).card := by
    intro k _
    rw [tilingRankCount_eq_card_psi hY hT₀ k]
    congr 1
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hle := (hpsi T).2
    omega
  rw [Finset.sum_congr rfl hcongr, ← Finset.card_biUnion]
  · congr 1
    ext T
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    have hle := (hpsi T).2
    have hup := hbound T
    exact ⟨(T.psi - T₀.psi).toNat, by omega, rfl⟩
  · intro a _ b _ hab
    simp only [Function.onFun, Finset.disjoint_left]
    intro T hTa hTb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hTa hTb
    exact hab (hTa.symm.trans hTb)

/-- **Transpose Rank-Reversal Theorem for Rectangles**:
If `rectBoard m n` is tileable and has top rank `M` (meaning a unique maximal tiling `T_top`
at rank `M`), then transposing reverses the rank counts:
`tilingRankCount (rectBoard n m) k = tilingRankCount (rectBoard m n) (M - k)` for all `k ≤ M`. -/
theorem tilingRankCount_rectBoard_transpose {m n M : ℕ}
    (hne : Nonempty (Tiling (rectBoard m n)))
    (hmax : ∀ T₀ : Tiling (rectBoard m n),
      IsMinimalTiling (rectBoard m n) T₀ →
      ∃ Ttop : Tiling (rectBoard m n),
        (∀ T' : Tiling (rectBoard m n), ¬ UpFlip (rectBoard m n) Ttop T') ∧
        UpFlipPath (rectBoard m n) M T₀ Ttop ∧
        (∀ T' : Tiling (rectBoard m n), ∃ d, UpFlipPath (rectBoard m n) d T' Ttop)) :
    ∀ k ≤ M, tilingRankCount (rectBoard n m) k = tilingRankCount (rectBoard m n) (M - k) := by
  classical
  rcases young_unique_minimal_and_graded (isYoungBoard_rectBoard m n) hne with
    ⟨T₀, hT₀min, huniq_mn, _, hpsi_mn⟩
  rcases hmax T₀ hT₀min with ⟨Ttop, hTtop_max, hpath_top, hto_top⟩
  have htop_tr_min : IsMinimalTiling (rectBoard n m) Ttop.transpose := by
    intro S hup
    have hup1 : UpFlip (rectBoard n m) S.transpose.transpose Ttop.transpose := by
      simpa [Tiling.transpose_transpose] using hup
    have hup2 : UpFlip (rectBoard m n) Ttop S.transpose := upFlip_transpose_iff.mp hup1
    exact hTtop_max S.transpose hup2
  have hne_nm : Nonempty (Tiling (rectBoard n m)) := ⟨Ttop.transpose⟩
  rcases young_unique_minimal_and_graded (isYoungBoard_rectBoard n m) hne_nm with
    ⟨S₀, _, huniq_nm, _, _⟩
  have hS₀_eq : Ttop.transpose = S₀ := (huniq_nm Ttop.transpose).mp htop_tr_min
  subst hS₀_eq
  intro k hk
  rw [tilingRankCount_eq_rankCountFrom huniq_nm, tilingRankCount_eq_rankCountFrom huniq_mn]
  unfold rankCountFrom
  refine Finset.card_bij (fun S _ => S.transpose) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    have hback : UpFlipPath (rectBoard m n) k S.transpose Ttop := by
      have h' : UpFlipPath (rectBoard n m) k Ttop.transpose S.transpose.transpose := by
        simpa [Tiling.transpose_transpose] using hS
      exact upFlipPath_transpose_iff.mp h'
    have hfrom := (hpsi_mn S.transpose).1
    have hcomb := hfrom.trans hback
    have hlen : (S.transpose.psi - T₀.psi).toNat + k = M :=
      upFlipPath_length_unique hcomb hpath_top
    have heq : (S.transpose.psi - T₀.psi).toNat = M - k := by omega
    exact heq ▸ hfrom
  · intro S₁ _ S₂ _ hEq
    have := congrArg Tiling.transpose hEq
    simpa [Tiling.transpose_transpose] using this
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    refine ⟨T.transpose, ?_, T.transpose_transpose⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hto_top T with ⟨d, hd⟩
    have hlen : (M - k) + d = M := upFlipPath_length_unique (hT.trans hd) hpath_top
    have hdk : d = k := by omega
    subst hdk
    exact upFlipPath_transpose_iff.mpr hd

end DominoFlips
