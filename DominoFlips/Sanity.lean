/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.SplitIfs

/-!
# Sanity Checks for the `DominoFlips` Challenge

Literal-mode sanity checks targeting the definitions in `Challenge.lean`. Every proof in this
`Sanity.lean` file compiles with zero `sorry`, zero `native_decide`, and standard axioms only
(whereas `Challenge.lean` itself holds the five intentional Palomar Comparator `sorry`
placeholders proved in `Solution.lean`). Contains representative affirmative and negative (mutant)
tests across the specification definitions in `DominoFlips.Challenge` (not a separate test of the
`HexagonElem` `Fintype` instance), together with representative hypothesis-satisfiability
witnesses for the satisfiable quantified clauses of the five compared theorems (not an explicit
witness for Theorem 1's descending-half index bounds) and a separate type-inhabitation check
(`paper_prop4_obstruction_nonvacuous`) for the intentionally contradictory nonexistence clause
of Proposition 4.
-/

@[expose] public section

namespace DominoFlipsSanity

open DominoFlips.Challenge

/-! ## Concrete small tilings and helper definitions -/

/-- The unique (empty) tiling of the empty `0 × 0` board. -/
def tilingEmpty : Tiling (rectBoard 0 0) where
  doms := ∅
  subset_board := fun _ h => absurd h (Finset.notMem_empty _)
  pairwise_disjoint := by simp
  biUnion_eq := rfl

private theorem tilingEmpty_unique (T : Tiling (rectBoard 0 0)) : T = tilingEmpty := by
  cases T with
  | mk doms sub pd bu =>
    have hdoms : doms = ∅ := by
      by_contra hne
      obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hsub := sub d hd
      cases d with
      | horiz r c =>
        have hmem : (r, c) ∈ rectBoard 0 0 := hsub (by simp [Domino.cells])
        simp [rectBoard] at hmem
      | vert r c =>
        have hmem : (r, c) ∈ rectBoard 0 0 := hsub (by simp [Domino.cells])
        simp [rectBoard] at hmem
    subst hdoms
    rfl

/-- Two horizontal dominoes tiling the `2 × 2` square. -/
def tiling2x2H : Tiling (rectBoard 2 2) where
  doms := hPair 0 0
  subset_board := by decide
  pairwise_disjoint := by
    intro d₁ hd₁ d₂ hd₂ hne
    simp only [Finset.mem_coe, hPair, Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
    rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  biUnion_eq := by decide

/-- Two vertical dominoes tiling the `2 × 2` square. -/
def tiling2x2V : Tiling (rectBoard 2 2) where
  doms := vPair 0 0
  subset_board := by decide
  pairwise_disjoint := by
    intro d₁ hd₁ d₂ hd₂ hne
    simp only [Finset.mem_coe, vPair, Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
    rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  biUnion_eq := by decide

/-- The constant-zero vector in `Width3Vec 1`. -/
def vec1Zero : Width3Vec 1 where
  val := fun _ => Tri.zero
  bond := fun _ h => by omega

/-- The empty order ideal of `HexagonElem 1`. -/
def hexIdealEmpty : HexOrderIdeal 1 where
  elems := ∅
  lower := fun _ _ h _ => absurd h (Finset.notMem_empty _)

/-- The singleton lower order ideal `{⟨0, false⟩}` of `HexagonElem 1`. -/
def hexIdealBot : HexOrderIdeal 1 where
  elems := {⟨⟨0, by decide⟩, false⟩}
  lower := by
    intro x y hy hle
    simp only [Finset.mem_singleton] at hy ⊢
    subst hy
    rcases x with ⟨⟨i, hi⟩, b⟩
    have h0 : i = 0 := by omega
    subst h0
    cases b
    · rfl
    · unfold hexLe at hle; simp at hle

/-! ## Representative hypothesis-satisfiability witnesses and binder-inhabitation checks for the compared theorems -/

/-- Theorem 1 and Proposition 2: the hypothesis `1 ≤ k` holds for `k = 1`. -/
theorem paper_thm1_width3_main_nonvacuous : ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

/-- For the `3 × n` clause of Theorem 1, `n = 2` satisfies `1 ≤ n` and `Even (3 * n)`. -/
theorem paper_thm1_flat_row_nonvacuous : ∃ (n : ℕ) (_ : 1 ≤ n) (_ : Even (3 * n)), True :=
  ⟨2, by norm_num, ⟨3, by norm_num⟩, trivial⟩

/-- Theorem 1, transposed clause: `m = 4` satisfies `1 ≤ m` and `Even (m * 3)`. -/
theorem paper_thm1_transposed_nonvacuous : ∃ (m : ℕ) (_ : 1 ≤ m) (_ : Even (m * 3)), True :=
  ⟨4, by norm_num, ⟨6, by norm_num⟩, trivial⟩

theorem paper_prop2_slice_lattice_nonvacuous : ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨2, by norm_num, trivial⟩

/-- Lemma 3, strict-positivity clause: `k = 4`, `j = 7` satisfy `k = 4 ∨ 6 ≤ k` and `j < 2k`. -/
theorem paper_lem3_um_involution_nonvacuous :
    ∃ (k : ℕ) (_ : k = 4 ∨ 6 ≤ k) (j : ℕ) (_ : j < 2 * k), True :=
  ⟨4, Or.inl rfl, 7, by norm_num, trivial⟩

private def allPosWord (m : ℕ) : StepWord m where
  val := fun _ => Tri.pos
  even_nonzero := fun _ _ h => Tri.noConfusion h

private theorem allPosWord_prefixHeight_pos {m p : ℕ} (hp : p < m) (hp0 : 0 < p) :
    0 < StepWord.prefixHeight (allPosWord m) p := by
  unfold StepWord.prefixHeight
  have hmem : (⟨0, Nat.lt_trans hp0 hp⟩ : Fin m) ∈
      (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < p) := by
    simp [hp0]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < p),
      (0 : ℤ) ≤ ((allPosWord m).val i).toInt := fun _ _ => by simp [allPosWord, Tri.toInt]
  have hpos : (0 : ℤ) < ((allPosWord m).val ⟨0, Nat.lt_trans hp0 hp⟩).toInt := by
    simp [allPosWord, Tri.toInt]
  exact Finset.sum_pos' hnonneg ⟨⟨0, Nat.lt_trans hp0 hp⟩, hmem, hpos⟩

/-- Lemma 3, condition (14) clause: the all-positive word of length `2 · 2 + 3 = 7` is
both admissible and event-free. -/
theorem paper_lem3_cond14_nonvacuous :
    ∃ (y : StepWord (2 * 2 + 3)) (_ : y.Admissible ∧ y.EventFree), True := by
  refine ⟨allPosWord (2 * 2 + 3), ⟨?_, ?_⟩, trivial⟩
  · intro p hp
    exact ⟨fun ⟨_, h, _⟩ => Tri.noConfusion h, fun ⟨h, _, _⟩ => Tri.noConfusion h⟩
  · intro p hp
    rintro (hA | hB | hT | hT')
    · rcases hA with ⟨_, _, _, h | h⟩ <;> exact Tri.noConfusion h
    · rcases hB with ⟨_, hodd, hph, _⟩
      have hp0 : 0 < p := by omega
      have hpos := allPosWord_prefixHeight_pos (m := 2 * 2 + 3) hp hp0
      omega
    · rcases hT with ⟨_, _, _, ⟨h, _, _⟩ | ⟨_, h, _⟩⟩ <;> exact Tri.noConfusion h
    · rcases hT' with ⟨_, _, _, _, _, _, _, _, _, h, _, _⟩
      exact Tri.noConfusion h

/-- Proposition 4, forced-palindromy clause: `m = 3`, `n = 2` (`Even 6`, `Odd 3`). -/
theorem paper_prop4_rect_sym_failures_nonvacuous :
    ∃ (m n : ℕ) (_ : Even (m * n)) (_ : Odd m ∨ Odd n ∨ m = n), True :=
  ⟨3, 2, ⟨3, by norm_num⟩, Or.inl ⟨1, by norm_num⟩, trivial⟩

/-- Proposition 4, obstruction clause (contradiction/nonexistence theorem whose combined trace,
block-nonnegativity, and principal-minor hypotheses are intentionally unsatisfiable; trace and
block-nonnegativity alone are satisfied by `diag(blockPoly 2, 0, 0)`): binder-inhabitation check
showing only that the matrix binder type `Matrix (Fin 3) (Fin 3) LPoly` is inhabited (by `0`,
which does not satisfy the combined obstruction hypotheses). -/
theorem paper_prop4_obstruction_nonvacuous : ∃ _M : Matrix (Fin 3) (Fin 3) LPoly, True :=
  ⟨0, trivial⟩

theorem isYoungBoard_rectBoard_2_2 : IsYoungBoard (rectBoard 2 2) := by
  intro r c r' c' h hr hc
  simp only [rectBoard, Finset.mem_product, Finset.mem_range] at h ⊢
  omega

/-- Proposition 5, universal Young-board clause: the `2 × 2` rectangle is a tileable Young board. -/
theorem paper_prop5_worked_and_staircase_nonvacuous :
    ∃ (B : Board) (_ : IsYoungBoard B) (_ : Nonempty (Tiling B)), True :=
  ⟨rectBoard 2 2, isYoungBoard_rectBoard_2_2, ⟨tiling2x2H⟩, trivial⟩

/-! ## Colouring, dominoes, and pairs -/

theorem sanity_isBlue_pos : isBlue 0 0 = true ∧ isBlue 1 1 = true ∧ isBlue 2 5 = false := by
  decide

theorem sanity_isBlue_neg : isBlue 0 1 ≠ true := by decide

theorem sanity_cells_pos :
    (Domino.horiz 0 0).cells = {(0, 0), (0, 1)} ∧ (Domino.vert 2 3).cells = {(2, 3), (3, 3)} :=
  ⟨rfl, rfl⟩

theorem sanity_cells_neg : (0, 1) ∉ (Domino.vert 0 0).cells := by decide

theorem sanity_vertWeight_pos :
    (Domino.vert 0 1).vertWeight = 1 ∧ (Domino.vert 1 1).vertWeight = -1 ∧
      (Domino.vert 0 2).vertWeight = -2 ∧ (Domino.horiz 3 4).vertWeight = 0 := by
  decide

/-- Mutant: a horizontal domino carries no weight, whatever its column. -/
theorem sanity_vertWeight_neg : (Domino.horiz 0 5).vertWeight ≠ 5 := by decide

theorem sanity_decEqDomino_pos :
    (instDecidableEqDomino.decEq (Domino.horiz 0 0) (Domino.horiz 0 0)).decide = true := rfl

theorem sanity_decEqDomino_neg :
    (instDecidableEqDomino.decEq (Domino.horiz 0 0) (Domino.vert 0 0)).decide ≠ true := by decide

theorem sanity_hPair_pos : Domino.horiz 0 0 ∈ hPair 0 0 ∧ Domino.horiz 1 0 ∈ hPair 0 0 := by
  decide

theorem sanity_hPair_neg : Domino.vert 0 0 ∉ hPair 0 0 := by decide

theorem sanity_vPair_pos : Domino.vert 0 0 ∈ vPair 0 0 ∧ Domino.vert 0 1 ∈ vPair 0 0 := by
  decide

theorem sanity_vPair_neg : Domino.horiz 0 0 ∉ vPair 0 0 := by decide

/-! ## Boards -/

theorem sanity_rectBoard_pos : (1, 2) ∈ rectBoard 2 3 ∧ (rectBoard 3 4).card = 12 := by
  refine ⟨?_, ?_⟩ <;> simp [rectBoard]

theorem sanity_rectBoard_neg : (2, 0) ∉ rectBoard 2 3 := by simp [rectBoard]

theorem sanity_youngBoard_pos : (1, 0) ∈ youngBoard [2, 1] ∧ (youngBoard [2, 1]).card = 3 := by
  decide

/-- Mutant: row 1 of the partition `[2, 1]` has a single cell. -/
theorem sanity_youngBoard_neg : (1, 1) ∉ youngBoard [2, 1] := by decide

theorem sanity_IsYoungBoard_pos : IsYoungBoard (rectBoard 2 2) := isYoungBoard_rectBoard_2_2

/-- Mutant: a board missing its corner cell is not a Young board. -/
theorem sanity_IsYoungBoard_neg : ¬ IsYoungBoard ({(0, 1)} : Board) := by
  intro h
  have := h 0 1 0 0 (by simp) le_rfl (Nat.zero_le 1)
  simp at this

theorem sanity_staircase40_pos : (0, 0) ∈ staircase40 ∧ (6, 0) ∈ staircase40 := by decide

theorem sanity_staircase40_neg : (0, 8) ∉ staircase40 := by decide

/-! ## Tilings, flips, paths, minimal tilings, and rank counts -/

theorem sanity_Tiling_pos : (tiling2x2H : Tiling (rectBoard 2 2)).doms = hPair 0 0 := rfl

/-- Mutant: the single-cell board `1 × 1` admits no domino tiling. -/
theorem sanity_Tiling_neg : ¬ Nonempty (Tiling (rectBoard 1 1)) := by
  rintro ⟨T⟩
  have hmem : (0, 0) ∈ T.doms.biUnion Domino.cells := by
    rw [T.biUnion_eq]
    decide
  obtain ⟨d, hd, _⟩ := Finset.mem_biUnion.mp hmem
  have hsub := T.subset_board d hd
  cases d with
  | horiz r c =>
    have h1 : (r, c + 1) ∈ rectBoard 1 1 := hsub (by simp [Domino.cells])
    simp [rectBoard] at h1
  | vert r c =>
    have h1 : (r + 1, c) ∈ rectBoard 1 1 := hsub (by simp [Domino.cells])
    simp [rectBoard] at h1

theorem sanity_psi_pos : Tiling.psi tiling2x2H = 0 ∧ Tiling.psi tiling2x2V = 1 := by
  constructor
  · simp [Tiling.psi, tiling2x2H, hPair, Domino.vertWeight]
  · simp [Tiling.psi, tiling2x2V, vPair, Domino.vertWeight, isBlue]

theorem sanity_psi_neg : Tiling.psi tiling2x2V ≠ 0 := by
  rw [sanity_psi_pos.2]
  decide

theorem sanity_UpFlipAt_pos : UpFlipAt (rectBoard 2 2) 0 0 tiling2x2H tiling2x2V := by
  simp only [UpFlipAt, show isBlue 0 0 = true from rfl, ↓reduceIte]
  exact ⟨by decide, by decide⟩

/-- Mutant: at blue `(0, 0)`, an up-flip cannot run backwards from vertical to horizontal. -/
theorem sanity_UpFlipAt_neg : ¬ UpFlipAt (rectBoard 2 2) 0 0 tiling2x2V tiling2x2H := by
  simp only [UpFlipAt, show isBlue 0 0 = true from rfl, ↓reduceIte]
  intro ⟨hsub, _⟩
  exact absurd (hsub (by decide : Domino.horiz 0 0 ∈ hPair 0 0)) (by decide)

theorem sanity_UpFlip_pos : UpFlip (rectBoard 2 2) tiling2x2H tiling2x2V :=
  ⟨0, 0, sanity_UpFlipAt_pos⟩

/-- Mutant: the empty `0 × 0` board admits no up-flips. -/
theorem sanity_UpFlip_neg : ¬ UpFlip (rectBoard 0 0) tilingEmpty tilingEmpty := by
  rintro ⟨r, c, h⟩
  unfold UpFlipAt at h
  split_ifs at h
  · have : Domino.horiz r c ∈ tilingEmpty.doms := h.1 (by simp [hPair])
    exact Finset.notMem_empty _ this
  · have : Domino.vert r c ∈ tilingEmpty.doms := h.1 (by simp [vPair])
    exact Finset.notMem_empty _ this

theorem sanity_UpFlipPath_pos : UpFlipPath (rectBoard 2 2) 1 tiling2x2H tiling2x2V :=
  UpFlipPath.step sanity_UpFlip_pos (UpFlipPath.refl _)

theorem sanity_UpFlipPath_neg : ¬ UpFlipPath (rectBoard 0 0) 1 tilingEmpty tilingEmpty := by
  intro h
  cases h with
  | @step _ _ T₂ _ hf _ =>
    have hT₂ : T₂ = tilingEmpty := tilingEmpty_unique T₂
    subst hT₂
    exact sanity_UpFlip_neg hf

theorem sanity_IsMinimalTiling_pos : IsMinimalTiling (rectBoard 0 0) tilingEmpty := by
  intro T' h
  have hT' : T' = tilingEmpty := tilingEmpty_unique T'
  subst hT'
  exact sanity_UpFlip_neg h

/-- Mutant: `tiling2x2V` is reachable by an up-flip from `tiling2x2H`, so it is not minimal. -/
theorem sanity_IsMinimalTiling_neg : ¬ IsMinimalTiling (rectBoard 2 2) tiling2x2V :=
  fun h => h tiling2x2H sanity_UpFlip_pos

theorem sanity_tilingRankCount_pos : tilingRankCount (rectBoard 0 0) 0 = 1 := by
  unfold tilingRankCount
  let wit : {T : Tiling (rectBoard 0 0) //
      ∃ T₀ : Tiling (rectBoard 0 0),
        (∀ T' : Tiling (rectBoard 0 0), IsMinimalTiling (rectBoard 0 0) T' ↔ T' = T₀) ∧
          UpFlipPath (rectBoard 0 0) 0 T₀ T} :=
    ⟨tilingEmpty, tilingEmpty, fun T' =>
      ⟨fun _ => tilingEmpty_unique T', fun h => h ▸ sanity_IsMinimalTiling_pos⟩,
      UpFlipPath.refl _⟩
  let e : {T : Tiling (rectBoard 0 0) //
      ∃ T₀ : Tiling (rectBoard 0 0),
        (∀ T' : Tiling (rectBoard 0 0), IsMinimalTiling (rectBoard 0 0) T' ↔ T' = T₀) ∧
          UpFlipPath (rectBoard 0 0) 0 T₀ T} ≃ Fin 1 :=
    { toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      invFun := fun _ => wit
      left_inv := fun x => Subtype.ext (tilingEmpty_unique x.1).symm
      right_inv := fun i => Fin.ext (by omega) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem sanity_tilingRankCount_neg : tilingRankCount (rectBoard 0 0) 1 ≠ 1 := by
  have hempty : IsEmpty {T : Tiling (rectBoard 0 0) //
      ∃ T₀ : Tiling (rectBoard 0 0),
        (∀ T' : Tiling (rectBoard 0 0), IsMinimalTiling (rectBoard 0 0) T' ↔ T' = T₀) ∧
          UpFlipPath (rectBoard 0 0) 1 T₀ T} := by
    refine ⟨fun x => ?_⟩
    rcases x with ⟨T, T₀, _, hp⟩
    have hT : T = tilingEmpty := tilingEmpty_unique T
    have hT₀ : T₀ = tilingEmpty := tilingEmpty_unique T₀
    subst hT; subst hT₀
    exact sanity_UpFlipPath_neg hp
  have h0 : tilingRankCount (rectBoard 0 0) 1 = 0 := by
    unfold tilingRankCount
    have e := Equiv.equivOfIsEmpty
      {T : Tiling (rectBoard 0 0) //
        ∃ T₀ : Tiling (rectBoard 0 0),
          (∀ T' : Tiling (rectBoard 0 0), IsMinimalTiling (rectBoard 0 0) T' ↔ T' = T₀) ∧
            UpFlipPath (rectBoard 0 0) 1 T₀ T} (Fin 0)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [h0]
  decide

theorem sanity_rankCountList_pos : rankCountList (rectBoard 0 0) 0 = [1] := by
  simp [rankCountList, sanity_tilingRankCount_pos]

theorem sanity_rankCountList_neg : rankCountList (rectBoard 0 0) 0 ≠ [0] := by
  rw [sanity_rankCountList_pos]
  decide

theorem sanity_upFlipCount_pos : upFlipCount (rectBoard 0 0) = 0 := by
  unfold upFlipCount
  have : IsEmpty {p : Tiling (rectBoard 0 0) × Tiling (rectBoard 0 0) //
      UpFlip (rectBoard 0 0) p.1 p.2} := by
    refine ⟨fun x => ?_⟩
    rcases x with ⟨⟨T₁, T₂⟩, hf⟩
    have h1 : T₁ = tilingEmpty := tilingEmpty_unique T₁
    have h2 : T₂ = tilingEmpty := tilingEmpty_unique T₂
    subst h1; subst h2
    exact sanity_UpFlip_neg hf
  have e := Equiv.equivOfIsEmpty
    {p : Tiling (rectBoard 0 0) × Tiling (rectBoard 0 0) //
      UpFlip (rectBoard 0 0) p.1 p.2} (Fin 0)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem sanity_upFlipCount_neg : upFlipCount (rectBoard 0 0) ≠ 1 := by
  rw [sanity_upFlipCount_pos]
  decide

theorem sanity_rankPolyReal_pos : rankPolyReal (rectBoard 0 0) 0 = 1 := by
  simp [rankPolyReal, sanity_tilingRankCount_pos]

theorem sanity_rankPolyReal_neg : rankPolyReal (rectBoard 0 0) 0 ≠ 0 := by
  rw [sanity_rankPolyReal_pos]
  exact one_ne_zero

/-! ## Unimodality, symmetry, and log-concavity of lists -/

theorem isUnimodal_of_peak {l : List ℕ} (m : ℕ)
    (hup : ∀ i j : Fin l.length, i.val ≤ j.val → j.val ≤ m → l[i.val] ≤ l[j.val])
    (hdn : ∀ i j : Fin l.length, m ≤ i.val → i.val ≤ j.val → l[j.val] ≤ l[i.val]) :
    IsUnimodal l :=
  ⟨m,
   fun i j hj hij hjm => hup ⟨i, lt_of_le_of_lt hij hj⟩ ⟨j, hj⟩ hij hjm,
   fun i j hj hij hmi => hdn ⟨i, lt_of_le_of_lt hij hj⟩ ⟨j, hj⟩ hmi hij⟩

theorem sanity_IsUnimodal_pos : IsUnimodal [1, 3, 3, 2] :=
  isUnimodal_of_peak 1 (by decide) (by decide)

/-- Mutant: a valley is not unimodal. -/
theorem sanity_IsUnimodal_neg : ¬ IsUnimodal [2, 1, 2] := by
  rintro ⟨m, h1, h2⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := h2 1 2 (by simp) (by omega) (by omega)
    simp at this
  · have := h1 0 1 (by simp) (by omega) (by omega)
    simp at this

theorem sanity_IsSymmetric_pos : IsSymmetric [1, 2, 1] := by
  unfold IsSymmetric
  decide

theorem sanity_IsSymmetric_neg : ¬ IsSymmetric [1, 2] := by
  unfold IsSymmetric
  decide

theorem sanity_IsLogConcave_pos : IsLogConcave [1, 2, 1] := by
  intro i hi
  have h0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
  subst h0
  simp

/-- Mutant: the 3 × 4 rank list fails log-concavity at its first triple (`1 · 2 > 1 · 1`). -/
theorem sanity_IsLogConcave_neg : ¬ IsLogConcave [1, 1, 2, 3, 2, 1, 1] := by
  intro h
  have := h 0 (by simp)
  simp at this

/-! ## `Tri`, `Width3Vec`, `HexagonElem`, and `HexOrderIdeal` -/

theorem sanity_Tri_toInt_pos :
    Tri.neg.toInt = -1 ∧ Tri.zero.toInt = 0 ∧ Tri.pos.toInt = 1 := by decide

theorem sanity_Tri_toInt_neg : Tri.neg.toInt ≠ 1 := by decide

theorem sanity_Tri_toNat_pos :
    Tri.neg.toNat = 0 ∧ Tri.zero.toNat = 1 ∧ Tri.pos.toNat = 2 := by decide

theorem sanity_Tri_toNat_neg : Tri.neg.toNat ≠ Tri.zero.toNat := by decide

theorem sanity_Tri_ofFin3_pos :
    Tri.ofFin3 0 = Tri.neg ∧ Tri.ofFin3 1 = Tri.zero ∧ Tri.ofFin3 2 = Tri.pos := by decide

theorem sanity_Tri_ofFin3_neg : Tri.ofFin3 0 ≠ Tri.pos := by decide

theorem sanity_Tri_toFin3_pos :
    Tri.toFin3 Tri.neg = 0 ∧ Tri.toFin3 Tri.zero = 1 ∧ Tri.toFin3 Tri.pos = 2 := by decide

theorem sanity_Tri_toFin3_neg : Tri.toFin3 Tri.neg ≠ 2 := by decide

theorem sanity_Tri_equivFin3_pos :
    Tri.equivFin3 1 = Tri.zero ∧ Tri.equivFin3.symm Tri.pos = 2 := ⟨rfl, rfl⟩

theorem sanity_Tri_equivFin3_neg : Tri.equivFin3 0 ≠ Tri.zero := by decide

theorem sanity_IsWidth3Vec_pos : IsWidth3Vec 2 (fun _ => Tri.pos) :=
  fun _ _ _ => ⟨rfl, rfl⟩

/-- Mutant: a nonzero odd coordinate must agree with both neighbours. -/
theorem sanity_IsWidth3Vec_neg : ¬ IsWidth3Vec 2 ![Tri.neg, Tri.pos, Tri.neg] := by
  intro h
  exact absurd (h 0 (by decide) (by decide)).1 (by decide)

theorem sanity_Width3Vec_pos : (Width3Vec.botVec 2).val ⟨0, by decide⟩ = Tri.neg := rfl

theorem sanity_Width3Vec_neg :
    (⟨fun _ => Tri.pos, fun _ _ _ => ⟨rfl, rfl⟩⟩ : Width3Vec 2) ≠ Width3Vec.botVec 2 := by
  intro h
  have := congrArg (fun v : Width3Vec 2 => v.val ⟨0, by decide⟩) h
  exact Tri.noConfusion this

theorem sanity_botVec_pos : (Width3Vec.botVec 2).coordSum = -3 := by decide

theorem sanity_botVec_neg : (Width3Vec.botVec 1).val ⟨0, by decide⟩ ≠ Tri.pos := by decide

theorem sanity_coordSum_pos : (Width3Vec.botVec 1).coordSum = -1 := by decide

theorem sanity_coordSum_neg : (Width3Vec.botVec 2).coordSum ≠ 0 := by decide

theorem sanity_le_pos :
    (Width3Vec.botVec 2).le ⟨fun _ => Tri.pos, fun _ _ _ => ⟨rfl, rfl⟩⟩ :=
  fun _ => Nat.zero_le _

theorem sanity_le_neg :
    ¬ (⟨fun _ => Tri.pos, fun _ _ _ => ⟨rfl, rfl⟩⟩ : Width3Vec 2).le (Width3Vec.botVec 2) := by
  intro h
  exact absurd (h ⟨0, by decide⟩) (by decide)

theorem sanity_UnitStepUp_pos : Width3Vec.UnitStepUp (Width3Vec.botVec 1) vec1Zero :=
  ⟨⟨0, by decide⟩, rfl, fun q hq => absurd (Fin.ext (by omega)) hq⟩

theorem sanity_UnitStepUp_neg :
    ¬ Width3Vec.UnitStepUp (Width3Vec.botVec 1) (Width3Vec.botVec 1) := by
  rintro ⟨p, hp, -⟩
  simp [Width3Vec.botVec, Tri.toInt] at hp

theorem sanity_covBy_pos : (Width3Vec.botVec 1).covBy vec1Zero := by
  refine ⟨fun _ => Nat.zero_le _, ?_, fun u h1 h2 => ?_⟩
  · intro h
    have := congrArg (fun v : Width3Vec 1 => v.val ⟨0, by decide⟩) h
    exact Tri.noConfusion this
  · cases hu : u.val ⟨0, by decide⟩
    · left
      cases u with
      | mk val bond =>
        congr 1; funext p
        have hp : p = ⟨0, by decide⟩ := Fin.ext (by omega)
        rw [hp]; exact hu
    · right
      cases u with
      | mk val bond =>
        congr 1; funext p
        have hp : p = ⟨0, by decide⟩ := Fin.ext (by omega)
        rw [hp]; exact hu
    · have hle := h2 ⟨0, by decide⟩
      rw [hu] at hle
      exact absurd hle (by decide)

theorem sanity_covBy_neg : ¬ (Width3Vec.botVec 1).covBy (Width3Vec.botVec 1) :=
  fun h => h.2.1 rfl

theorem sanity_HexagonElem_pos : (⟨⟨0, by decide⟩, false⟩ : HexagonElem 1).top = false := rfl

theorem sanity_HexagonElem_neg :
    (⟨⟨0, by decide⟩, false⟩ : HexagonElem 1) ≠ ⟨⟨0, by decide⟩, true⟩ := by decide

theorem sanity_hexLe_pos :
    hexLe (⟨⟨0, by decide⟩, false⟩ : HexagonElem 2) ⟨⟨0, by decide⟩, true⟩ :=
  Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

theorem sanity_hexLe_neg :
    ¬ hexLe (⟨⟨0, by decide⟩, true⟩ : HexagonElem 2) ⟨⟨0, by decide⟩, false⟩ := by
  unfold hexLe
  decide

theorem sanity_hexCovBy_pos :
    hexCovBy (⟨⟨0, by decide⟩, false⟩ : HexagonElem 1) ⟨⟨0, by decide⟩, true⟩ := by
  refine ⟨Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), by decide, fun z _ _ => ?_⟩
  rcases z with ⟨⟨i, hi⟩, b⟩
  have h0 : i = 0 := by omega
  subst h0
  cases b <;> simp

theorem sanity_hexCovBy_neg :
    ¬ hexCovBy (⟨⟨0, by decide⟩, false⟩ : HexagonElem 1) ⟨⟨0, by decide⟩, false⟩ :=
  fun h => h.2.1 rfl

theorem sanity_HexOrderIdeal_pos : (hexIdealEmpty : HexOrderIdeal 1).elems = ∅ := rfl

theorem sanity_HexOrderIdeal_neg : (hexIdealEmpty : HexOrderIdeal 1) ≠ hexIdealBot := by
  intro h
  have := congrArg HexOrderIdeal.elems h
  exact absurd this (by decide)

/-! ## Laurent-polynomial definitions, `S`, `D`, `V`, and `Tmat` -/

private theorem lp_coeff_qPow (n s : ℤ) : (qPow n).coeff s = if n = s then 1 else 0 := by
  change (Finsupp.single n (1 : ℤ)) s = if n = s then 1 else 0
  rw [Finsupp.single_apply]

private theorem lp_coeff_one (s : ℤ) : (1 : LPoly).coeff s = if (0 : ℤ) = s then 1 else 0 := by
  change (Finsupp.single (0 : ℤ) (1 : ℤ)) s = if (0 : ℤ) = s then 1 else 0
  rw [Finsupp.single_apply]

private theorem lp_coeff_add (f g : LPoly) (n : ℤ) : (f + g).coeff n = f.coeff n + g.coeff n := rfl

private theorem lp_coeff_neg (f : LPoly) (n : ℤ) : (-f).coeff n = -f.coeff n := rfl

private theorem lp_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → LPoly) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change ((f a).coeff + (∑ i ∈ t, f i).coeff) n = _
    rw [Finsupp.add_apply, ih]

private theorem lp_coeff_natCast_mul (a : ℕ) (f : LPoly) (n : ℤ) :
    ((a : LPoly) * f).coeff n = (a : ℤ) * f.coeff n := by
  have h : (a : LPoly) = LaurentPolynomial.C (a : ℤ) := by simp
  rw [h, ← LaurentPolynomial.smul_eq_C_mul]
  rfl

theorem sanity_qPow_pos : (qPow 2).coeff 2 = 1 := by
  simp [lp_coeff_qPow]

theorem sanity_qPow_neg : (qPow 2).coeff 0 ≠ 1 := by
  simp [lp_coeff_qPow]

theorem sanity_uPoly_pos : uPoly.coeff 1 = 1 ∧ uPoly.coeff (-1) = 1 := by
  simp [uPoly, lp_coeff_qPow]

theorem sanity_uPoly_neg : uPoly.coeff 0 ≠ 1 := by
  simp [uPoly, lp_coeff_qPow]

theorem sanity_cPoly_pos : cPoly.coeff 2 = 1 ∧ cPoly.coeff (-2) = 1 := by
  simp [cPoly, lp_coeff_qPow]

theorem sanity_cPoly_neg : cPoly.coeff 0 ≠ 1 := by
  simp [cPoly, lp_coeff_qPow]

theorem sanity_blockPoly_pos : blockPoly 0 = qPow 0 := by
  simp [blockPoly]

theorem sanity_blockPoly_neg : (blockPoly 0).coeff 1 ≠ 1 := by
  simp [blockPoly, lp_coeff_qPow]

theorem sanity_IsSymmLP_pos : IsSymmLP uPoly := by
  intro s
  simp only [uPoly, lp_coeff_add, lp_coeff_qPow]
  split_ifs <;> omega

/-- Mutant: a single monomial `q^1` is not symmetric. -/
theorem sanity_IsSymmLP_neg : ¬ IsSymmLP (qPow 1) := by
  intro h
  have := h 1
  simp [lp_coeff_qPow] at this

private theorem blockPoly_coeff_zero (j : ℕ) : (blockPoly j).coeff 0 = 1 := by
  unfold blockPoly
  rw [lp_coeff_sum]
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp [lp_coeff_qPow]
  · intro b _ hb
    simp [lp_coeff_qPow, hb]
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h

theorem sanity_IsBlockNonneg_pos : IsBlockNonneg (blockPoly 0) :=
  ⟨1, fun _ => 1, by simp⟩

/-- Mutant: `-1` cannot be a nonnegative combination of centered flat rows. -/
theorem sanity_IsBlockNonneg_neg : ¬ IsBlockNonneg (-(1 : LPoly)) := by
  rintro ⟨N, m, h⟩
  have hc := congrArg (fun f : LPoly => f.coeff 0) h
  have h1 : (-(1 : LPoly)).coeff 0 = -1 := by
    rw [lp_coeff_neg, lp_coeff_one]
    simp
  have h2 : (∑ j ∈ Finset.range N, (m j : LPoly) * blockPoly j).coeff 0 =
      ∑ j ∈ Finset.range N, (m j : ℤ) := by
    rw [lp_coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lp_coeff_natCast_mul, blockPoly_coeff_zero, mul_one]
  rw [h1, h2] at hc
  have hnn : (0 : ℤ) ≤ ∑ j ∈ Finset.range N, (m j : ℤ) :=
    Finset.sum_nonneg fun j _ => Nat.cast_nonneg (m j)
  omega

theorem sanity_S_pos : S 0 = 1 := rfl

theorem sanity_S_neg : (S 0).coeff 1 ≠ 1 := by
  simp [S, lp_coeff_one]

theorem sanity_D_pos : D 0 = 1 := rfl

theorem sanity_D_neg : (D 0).coeff 1 ≠ 1 := by
  simp [D, lp_coeff_one]

theorem sanity_V_pos : V 0 = 1 ∧ V 1 = cPoly := ⟨rfl, rfl⟩

theorem sanity_V_neg : (V 1).coeff 0 ≠ 1 := by
  simp [V, cPoly, lp_coeff_qPow]

theorem sanity_Tmat_pos : Tmat 0 0 = 1 ∧ Tmat 1 0 = qPow 1 := ⟨rfl, rfl⟩

theorem sanity_Tmat_neg : (Tmat 1 0).coeff 0 ≠ 1 := by
  simp [Tmat, lp_coeff_qPow]

/-! ## Step words, UM-words, events, the five conditions in `SatisfiesCond14`, and block multiplicities -/

theorem sanity_StepWord_pos : (⟨![Tri.pos], by decide⟩ : StepWord 1).val 0 = Tri.pos := rfl

/-- Mutant: even positions of a step word are never level. -/
theorem sanity_StepWord_neg : ¬ ∃ y : StepWord 1, y.val 0 = Tri.zero :=
  fun ⟨y, h⟩ => y.even_nonzero 0 rfl h

theorem sanity_UMWord_pos : ∃ y : UMWord 1, y.val ⟨0, by decide⟩ = Tri.pos :=
  ⟨⟨![Tri.pos], by decide⟩, rfl⟩

theorem sanity_UMWord_neg : ¬ ∃ y : UMWord 1, y.val ⟨0, by decide⟩ = Tri.zero :=
  fun ⟨y, h⟩ => y.even_nonzero ⟨0, by decide⟩ rfl h

theorem sanity_prefixHeight_pos :
    (⟨![Tri.pos, Tri.neg], by decide⟩ : StepWord 2).prefixHeight 1 = 1 := by decide

theorem sanity_prefixHeight_neg :
    (⟨![Tri.pos, Tri.neg], by decide⟩ : StepWord 2).prefixHeight 1 ≠ 0 := by decide

theorem sanity_endHeight_pos :
    (⟨![Tri.pos, Tri.zero, Tri.neg], by decide⟩ : StepWord 3).endHeight = 0 := by decide

theorem sanity_endHeight_neg :
    (⟨![Tri.pos, Tri.zero, Tri.neg], by decide⟩ : StepWord 3).endHeight ≠ 1 := by decide

theorem sanity_Admissible_pos : (⟨![Tri.pos, Tri.pos], by decide⟩ : StepWord 2).Admissible := by
  intro p hp
  have h0 : p = 0 := by omega
  subst h0
  exact ⟨fun ⟨_, h, _⟩ => by simp at h, fun ⟨h, _, _⟩ => by simp at h⟩

/-- Mutant: an up step followed by a down step from height `≥ 0` is excluded. -/
theorem sanity_Admissible_neg : ¬ (⟨![Tri.pos, Tri.neg], by decide⟩ : StepWord 2).Admissible := by
  intro h
  exact (h 0 (by decide)).1 ⟨rfl, rfl, by decide⟩

theorem sanity_EventA_pos :
    EventA (⟨![Tri.pos, Tri.zero, Tri.neg, Tri.zero], by decide⟩ : StepWord 4) 3 :=
  ⟨by decide, rfl, by decide, Or.inl rfl⟩

theorem sanity_EventA_neg : ¬ EventA (⟨![Tri.pos], by decide⟩ : StepWord 1) 0 := by
  rintro ⟨-, h, -⟩
  exact absurd h (by decide)

theorem sanity_EventB_pos : EventB (⟨![Tri.neg, Tri.zero], by decide⟩ : StepWord 2) 1 :=
  ⟨by decide, rfl, by decide, Or.inl rfl⟩

theorem sanity_EventB_neg : ¬ EventB (⟨![Tri.pos, Tri.pos], by decide⟩ : StepWord 2) 1 := by
  rintro ⟨-, -, h, -⟩
  exact absurd h (by decide)

theorem sanity_EventT_pos : EventT (⟨![Tri.neg, Tri.neg, Tri.neg], by decide⟩ : StepWord 3) 0 :=
  ⟨by decide, rfl, by decide, Or.inl ⟨rfl, rfl, rfl⟩⟩

theorem sanity_EventT_neg : ¬ EventT (⟨![Tri.pos, Tri.pos, Tri.pos], by decide⟩ : StepWord 3) 0 := by
  rintro ⟨_, _, _, h⟩
  rcases h with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
  · simp at h1
  · simp at h2

theorem sanity_EventT'_pos :
    EventT' (⟨![Tri.pos, Tri.pos, Tri.neg, Tri.zero, Tri.neg], by decide⟩ : StepWord 5) 3 :=
  ⟨⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, rfl, rfl, rfl, rfl, rfl, by decide,
    rfl, rfl, Or.inr rfl⟩

theorem sanity_EventT'_neg : ¬ EventT' (⟨![Tri.pos], by decide⟩ : StepWord 1) 0 := by
  rintro ⟨i0, -, -, h, -⟩
  omega

theorem sanity_HasEvent_pos : HasEvent (⟨![Tri.neg, Tri.zero], by decide⟩ : StepWord 2) 1 :=
  Or.inr (Or.inl sanity_EventB_pos)

theorem sanity_HasEvent_neg : ¬ HasEvent (⟨![Tri.pos], by decide⟩ : StepWord 1) 0 := by
  rintro (hA | hB | hT | hT')
  · exact sanity_EventA_neg hA
  · rcases hB with ⟨-, h, -⟩; exact absurd h (by decide)
  · rcases hT with ⟨h, -⟩; omega
  · exact sanity_EventT'_neg hT'

theorem sanity_EventFree_pos : (⟨![Tri.pos], by decide⟩ : StepWord 1).EventFree := by
  intro p hp
  have h0 : p = 0 := by omega
  subst h0
  exact sanity_HasEvent_neg

theorem sanity_EventFree_neg : ¬ (⟨![Tri.neg, Tri.zero], by decide⟩ : StepWord 2).EventFree :=
  fun h => h 1 (by decide) sanity_HasEvent_pos

theorem sanity_SatisfiesCond14_pos :
    (⟨![Tri.pos, Tri.pos, Tri.pos], by decide⟩ : StepWord (2 * 0 + 3)).SatisfiesCond14 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have hr' : r ≤ 3 := by omega
    interval_cases r <;> decide
  · intro p hp ⟨_, h⟩
    have hp' : p < 2 := by omega
    interval_cases p <;> simp at h
  · intro p hp hodd _
    have hp' : p < 3 := by omega
    interval_cases p <;> first | exact absurd hodd (by decide) | rfl
  · intro p hp2 _ _ ⟨_, h, _⟩
    have h0 : p = 0 := by omega
    subst h0
    simp at h
  · rintro ⟨h, -⟩
    exact absurd h (by decide)

theorem sanity_SatisfiesCond14_neg :
    ¬ (⟨![Tri.neg, Tri.neg, Tri.neg], by decide⟩ : StepWord (2 * 0 + 3)).SatisfiesCond14 :=
  fun h => absurd (h.1 1 (by decide)) (by decide)

theorem sanity_eventFreeCount_pos : 0 < eventFreeCount 1 1 := by
  classical
  unfold eventFreeCount
  refine Finset.card_pos.mpr ⟨⟨![Tri.pos], by decide⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, sanity_EventFree_pos, by decide⟩
  intro p hp
  omega

theorem sanity_eventFreeCount_neg : eventFreeCount 1 0 ≠ 1 := by
  have h0 : eventFreeCount 1 0 = 0 := by
    classical
    unfold eventFreeCount
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨_, _, hend⟩
    have hne := y.even_nonzero ⟨0, by decide⟩ rfl
    have hsum : y.endHeight = (y.val ⟨0, by decide⟩).toInt := by
      unfold StepWord.endHeight StepWord.prefixHeight
      have hfilt : (Finset.univ : Finset (Fin 1)).filter (fun i : Fin 1 => i.val < 1) =
          {⟨0, by decide⟩} := by decide
      rw [hfilt, Finset.sum_singleton]
    rw [hsum] at hend
    cases hv : y.val ⟨0, by decide⟩
    · rw [hv] at hend; exact absurd hend (by decide)
    · exact hne hv
    · rw [hv] at hend; exact absurd hend (by decide)
  rw [h0]
  decide

theorem sanity_width3BlockMult_pos : width3BlockMult 1 1 = 1 := by
  simp [width3BlockMult]

theorem sanity_width3BlockMult_neg : width3BlockMult 1 0 ≠ 1 := by
  simp [width3BlockMult]

end DominoFlipsSanity
