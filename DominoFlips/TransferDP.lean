/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DominoFlips.GeneratingFunction

import Mathlib.Tactic

/-!
# Verified Pure-Kernel Cell-by-Cell Transfer-Matrix DP & Tiling Enumerator

Provides two verified, pure-kernel computational engines proved 100% sound and complete against
the mathematical definitions `Tiling B`, `Tiling.psi`, `UpFlip B`, and `tilingRankCount B`:

1. **Cell-by-cell Transfer-Matrix DP (`dpPoly`)**:
   Sweeps any finite board `B` given in strictly increasing column-major order `(c, r)`,
   maintaining a frontier of covered future cells paired with sparse `ℤ`-exponent polynomials.
   Proves `polyToLPoly (dpPoly cells) = ∑ T : Tiling B, qPow T.psi` unconditionally.
   Combined with `Thurston.young_unique_minimal_and_graded`, `youngBoard_dp_rankCounts` extracts
   exact tiling counts and exact flip-rank sequences `rankCountList B M` for any Young diagram
   (including `4 × 4`, `4 × 6`, `5 × 6`, and the 40-square non-unimodal staircase counterexample
   `youngBoard [8, 7, 6, 6, 6, 6, 1]` with 580 tilings).
2. **Verified Tiling Enumerator & Up-Flip Edge Counter (`enumTilings`, `upFlipCount`)**:
   Exact bijection between `enumTilings cells` and `Tiling B`, plus for each source tiling `T₁`
   an exact bijection between outgoing directed up-flip edges `UpFlip B T₁ T₂` and `2 × 2` flip
   sites valid in `T₁`, summed over all source tilings `T₁` to verify exact flip-graph edge counts
   (e.g., `2`, `14`, `70`, `78`).
-/

@[expose] public section

namespace DominoFlips

/-! ## Column-Major Cell Order and Sorted Frontiers -/

/-- Strict column-major order on grid cells: `(r₁, c₁) < (r₂, c₂)` iff `c₁ < c₂` or
(`c₁ = c₂` and `r₁ < r₂`). -/
def cellLt (a b : ℕ × ℕ) : Bool :=
  decide (a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 < b.1))

theorem cellLt_iff (a b : ℕ × ℕ) :
    cellLt a b = true ↔ a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 < b.1) := by
  simp [cellLt]

theorem cellLt_irrefl (a : ℕ × ℕ) : cellLt a a = false := by
  simp [cellLt]

theorem cellLt_trans {a b c : ℕ × ℕ} (hab : cellLt a b = true) (hbc : cellLt b c = true) :
    cellLt a c = true := by
  rw [cellLt_iff] at hab hbc ⊢
  omega

theorem cellLt_asym {a b : ℕ × ℕ} (hab : cellLt a b = true) : cellLt b a = false := by
  rw [Bool.eq_false_iff]
  intro hba
  have := cellLt_trans hab hba
  rw [cellLt_irrefl] at this
  cases this

theorem cellLt_ne {a b : ℕ × ℕ} (hab : cellLt a b = true) : a ≠ b := by
  rintro rfl
  rw [cellLt_irrefl] at hab
  cases hab

theorem cellLt_trichotomy (a b : ℕ × ℕ) :
    cellLt a b = true ∨ a = b ∨ cellLt b a = true := by
  by_cases h1 : a.2 < b.2
  · exact Or.inl ((cellLt_iff a b).mpr (Or.inl h1))
  · by_cases h2 : b.2 < a.2
    · exact Or.inr (Or.inr ((cellLt_iff b a).mpr (Or.inl h2)))
    · have hc : a.2 = b.2 := by omega
      by_cases h3 : a.1 < b.1
      · exact Or.inl ((cellLt_iff a b).mpr (Or.inr ⟨hc, h3⟩))
      · by_cases h4 : b.1 < a.1
        · exact Or.inr (Or.inr ((cellLt_iff b a).mpr (Or.inr ⟨hc.symm, h4⟩)))
        · exact Or.inr (Or.inl (Prod.ext (by omega) hc))

/-- Strictly increasing list under `cellLt`. -/
def StrictSorted (l : List (ℕ × ℕ)) : Prop :=
  l.Pairwise (fun a b => cellLt a b = true)

instance instDecidableStrictSorted (l : List (ℕ × ℕ)) : Decidable (StrictSorted l) :=
  inferInstanceAs (Decidable (l.Pairwise (fun a b => cellLt a b = true)))

/-- Fast membership test on a strictly sorted cell list. -/
def memSorted (q : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | h :: t => if q == h then true else if cellLt q h then false else memSorted q t

theorem memSorted_eq_true_iff {q : ℕ × ℕ} {l : List (ℕ × ℕ)} (hl : StrictSorted l) :
    memSorted q l = true ↔ q ∈ l := by
  induction l with
  | nil => simp [memSorted]
  | cons h t ih =>
    rw [StrictSorted, List.pairwise_cons] at hl
    unfold memSorted
    by_cases hqh : q = h
    · subst hqh; simp
    · have hbeq : (q == h) = false := beq_false_of_ne hqh
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, hqh, false_or]
      cases hlt : cellLt q h with
      | true =>
        simp only [↓reduceIte, Bool.false_eq_true, false_iff]
        intro hmem
        have hhq : cellLt h q = true := hl.1 q hmem
        have hfalse := cellLt_asym hlt
        rw [hhq] at hfalse; cases hfalse
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hl.2

/-- Insert a cell into a strictly sorted frontier list, preserving strict sortedness. -/
def frontInsert (q : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [q]
  | h :: t =>
    if q == h then h :: t
    else if cellLt q h then q :: h :: t
    else h :: frontInsert q t

theorem mem_frontInsert (q x : ℕ × ℕ) (f : List (ℕ × ℕ)) :
    x ∈ frontInsert q f ↔ x = q ∨ x ∈ f := by
  induction f with
  | nil => simp [frontInsert]
  | cons h t ih =>
    unfold frontInsert
    by_cases hqh : q = h
    · subst hqh; simp
    · have hbeq : (q == h) = false := beq_false_of_ne hqh
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · simp [List.mem_cons]
      · simp only [List.mem_cons, ih]; tauto

theorem toFinset_frontInsert (q : ℕ × ℕ) (f : List (ℕ × ℕ)) :
    (frontInsert q f).toFinset = insert q f.toFinset := by
  ext x
  simp [mem_frontInsert]

theorem strictSorted_frontInsert {q : ℕ × ℕ} {f : List (ℕ × ℕ)} (hf : StrictSorted f) :
    StrictSorted (frontInsert q f) := by
  induction f with
  | nil => simp [frontInsert, StrictSorted]
  | cons h t ih =>
    rw [StrictSorted, List.pairwise_cons] at hf
    unfold frontInsert
    by_cases hqh : q = h
    · subst hqh
      simp only [beq_self_eq_true, ↓reduceIte]
      exact List.pairwise_cons.mpr hf
    · have hbeq : (q == h) = false := beq_false_of_ne hqh
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      cases hlt : cellLt q h with
      | true =>
        simp only [↓reduceIte]
        rw [StrictSorted, List.pairwise_cons]
        refine ⟨?_, List.pairwise_cons.mpr hf⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hyt
        · exact hlt
        · exact cellLt_trans hlt (hf.1 y hyt)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hhq : cellLt h q = true := by
          rcases cellLt_trichotomy q h with h1 | h2 | h3
          · rw [h1] at hlt; cases hlt
          · exact absurd h2 hqh
          · exact h3
        rw [StrictSorted, List.pairwise_cons]
        refine ⟨?_, ih hf.2⟩
        intro y hy
        rw [mem_frontInsert] at hy
        rcases hy with rfl | hyt
        · exact hhq
        · exact hf.1 y hyt

/-- Lexicographic comparator on frontiers (`List (ℕ × ℕ)`) for `StateMap` merging. -/
def frontCmp : List (ℕ × ℕ) → List (ℕ × ℕ) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: t₁, b :: t₂ =>
    if a == b then frontCmp t₁ t₂
    else if cellLt a b then .lt
    else .gt

theorem eq_of_frontCmp_eq : ∀ {f₁ f₂ : List (ℕ × ℕ)}, frontCmp f₁ f₂ = .eq → f₁ = f₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [frontCmp] at h
  | _ :: _, [], h => by simp [frontCmp] at h
  | a :: t₁, b :: t₂, h => by
    unfold frontCmp at h
    by_cases hab : a = b
    · subst hab
      simp only [beq_self_eq_true, ↓reduceIte] at h
      exact congrArg (a :: ·) (eq_of_frontCmp_eq h)
    · have hbeq : (a == b) = false := beq_false_of_ne hab
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h

/-! ## Key Domino Placement Geometry Lemmas -/

/-- Any domino covering `p = (r, c)` whose cells are all `≥ p` in column-major order must be
either `Domino.vert r c` or `Domino.horiz r c`. -/
theorem domino_eq_horiz_or_vert_of_min {r c : ℕ} {d : Domino}
    (hmem : (r, c) ∈ d.cells)
    (hmin : ∀ q ∈ d.cells, q = (r, c) ∨ cellLt (r, c) q = true) :
    d = Domino.vert r c ∨ d = Domino.horiz r c := by
  cases d with
  | horiz r' c' =>
    rw [Domino.mem_cells_horiz] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, hc⟩
    · exact Or.inr rfl
    · have h0 := hmin (r, c') (by simp [Domino.cells])
      rcases h0 with h | h
      · simp only [Prod.mk.injEq] at h; omega
      · rw [cellLt_iff] at h; dsimp only at h; omega
  | vert r' c' =>
    rw [Domino.mem_cells_vert] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨hr, rfl⟩
    · exact Or.inl rfl
    · have h0 := hmin (r', c) (by simp [Domino.cells])
      rcases h0 with h | h
      · simp only [Prod.mk.injEq] at h; omega
      · rw [cellLt_iff] at h; dsimp only at h; omega

/-- Removing a domino `d` from a tiling `T : Tiling B` with `d ∈ T.doms` gives a tiling of
`B \ d.cells`. -/
def Tiling.removeDomino {B : Board} (T : Tiling B) (d : Domino) (hd : d ∈ T.doms) :
    Tiling (B \ d.cells) where
  doms := T.doms.erase d
  subset_board := by
    intro d' hd'
    have hne : d' ≠ d := (Finset.mem_erase.mp hd').1
    have hd'T : d' ∈ T.doms := (Finset.mem_erase.mp hd').2
    intro p hp
    refine Finset.mem_sdiff.mpr ⟨T.subset_board d' hd'T hp, ?_⟩
    intro hpd
    exact Finset.disjoint_left.mp (T.pairwise_disjoint hd'T hd hne) hp hpd
  pairwise_disjoint := fun d₁ hd₁ d₂ hd₂ hne =>
    T.pairwise_disjoint (Finset.mem_erase.mp hd₁).2 (Finset.mem_erase.mp hd₂).2 hne
  biUnion_eq := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro ⟨d', ⟨hne, hd'T⟩, hp⟩
      refine ⟨T.subset_board d' hd'T hp, fun hpd => ?_⟩
      exact Finset.disjoint_left.mp (T.pairwise_disjoint hd'T hd hne) hp hpd
    · rintro ⟨hpB, hpnot⟩
      rcases T.exists_unique_cover hpB with ⟨d', ⟨hd'T, hpd'⟩, _⟩
      refine ⟨d', ⟨?_, hd'T⟩, hpd'⟩
      rintro rfl
      exact hpnot hpd'

/-- Adding a domino `d` with `d.cells ⊆ B` to a tiling of `B \ d.cells` recovers a tiling of `B`. -/
def Tiling.addDomino {B : Board} (d : Domino) (hdB : d.cells ⊆ B)
    (T' : Tiling (B \ d.cells)) : Tiling B where
  doms := insert d T'.doms
  subset_board := by
    intro d' hd'
    rcases Finset.mem_insert.mp hd' with rfl | hd'
    · exact hdB
    · exact Finset.Subset.trans (T'.subset_board d' hd') Finset.sdiff_subset
  pairwise_disjoint := by
    intro d₁ hd₁ d₂ hd₂ hne
    simp only [Finset.mem_coe, Finset.mem_insert] at hd₁ hd₂
    rcases hd₁ with rfl | hd₁ <;> rcases hd₂ with rfl | hd₂
    · exact absurd rfl hne
    · simp only [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_sdiff.mp (T'.subset_board d₂ hd₂ hp2)).2 hp1
    · simp only [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_sdiff.mp (T'.subset_board d₁ hd₁ hp1)).2 hp2
    · exact T'.pairwise_disjoint hd₁ hd₂ hne
  biUnion_eq := by
    rw [Finset.biUnion_insert, T'.biUnion_eq, Finset.union_sdiff_of_subset hdB]

theorem Tiling.notMem_doms_of_disjoint_board {B : Board} (d : Domino)
    (T' : Tiling (B \ d.cells)) : d ∉ T'.doms := by
  intro hd
  have hne : d.cells.Nonempty := by cases d <;> simp [Domino.cells]
  rcases hne with ⟨p, hp⟩
  exact (Finset.mem_sdiff.mp (T'.subset_board d hd hp)).2 hp

theorem Tiling.psi_addDomino {B : Board} (d : Domino) (hdB : d.cells ⊆ B)
    (T' : Tiling (B \ d.cells)) :
    (Tiling.addDomino d hdB T').psi = d.vertWeight + T'.psi := by
  unfold Tiling.psi Tiling.addDomino
  dsimp only
  rw [Finset.sum_insert (Tiling.notMem_doms_of_disjoint_board d T')]

/-! ## Sparse `ℤ`-Exponent Polynomials (`SparsePoly`) -/

/-- Sparse `ℤ`-exponent polynomial with `ℕ` coefficients, kept sorted for fast DP merging. -/
abbrev SparsePoly := List (ℤ × ℕ)

/-- Linear-time merge step: inserts `(e₁, n₁)` and merges the tail via `cont`,
using pure structural recursion on `q` so the Lean 4 kernel reduces it cleanly by `rfl`. -/
def polyMergeStep (e₁ : ℤ) (n₁ : ℕ) (cont : SparsePoly → SparsePoly) : SparsePoly → SparsePoly
  | [] => (e₁, n₁) :: cont []
  | (e₂, n₂) :: t₂ =>
    if e₁ < e₂ then (e₁, n₁) :: cont ((e₂, n₂) :: t₂)
    else if e₂ < e₁ then (e₂, n₂) :: polyMergeStep e₁ n₁ cont t₂
    else (e₁, n₁ + n₂) :: cont t₂

/-- Linear-time sorted merge addition of sparse polynomials (100% pure structural recursion). -/
def polyAdd : SparsePoly → SparsePoly → SparsePoly
  | [], q => q
  | (e₁, n₁) :: t₁, q => polyMergeStep e₁ n₁ (polyAdd t₁) q

/-- Multiply a sparse polynomial by `q^w` (shift every exponent by `w`). -/
def polyShift (w : ℤ) (p : SparsePoly) : SparsePoly :=
  p.map fun x => (x.1 + w, x.2)

/-- Extract the coefficient of `q^e` in a sparse polynomial. -/
def polyCoeff (p : SparsePoly) (e : ℤ) : ℕ :=
  ((p.filter fun x => x.1 == e).map Prod.snd).sum

/-- Total sum of coefficients (`q = 1`) in a sparse polynomial. -/
def polyTotal (p : SparsePoly) : ℕ :=
  (p.map Prod.snd).sum

noncomputable section

/-- Exact semantics of `SparsePoly` inside `LPoly = ℤ[q, q⁻¹]`. -/
def polyToLPoly (p : SparsePoly) : LPoly :=
  (p.map fun x => (x.2 : LPoly) * qPow x.1).sum

theorem polyToLPoly_nil : polyToLPoly [] = 0 := rfl

theorem polyToLPoly_cons (e : ℤ) (n : ℕ) (t : SparsePoly) :
    polyToLPoly ((e, n) :: t) = (n : LPoly) * qPow e + polyToLPoly t := rfl

theorem polyToLPoly_one : polyToLPoly [(0, 1)] = 1 := by
  simp [polyToLPoly, qPow_zero]

private theorem polyToLPoly_mergeStep (e₁ : ℤ) (n₁ : ℕ) (cont : SparsePoly → SparsePoly)
    (tSum : LPoly) (hcont : ∀ r, polyToLPoly (cont r) = tSum + polyToLPoly r)
    (q : SparsePoly) :
    polyToLPoly (polyMergeStep e₁ n₁ cont q) =
      (n₁ : LPoly) * qPow e₁ + tSum + polyToLPoly q := by
  induction q with
  | nil =>
    simp only [polyMergeStep, polyToLPoly_cons, polyToLPoly_nil, hcont, add_zero]
  | cons hd tl ih =>
    rcases hd with ⟨e₂, n₂⟩
    unfold polyMergeStep
    split_ifs with h1 h2
    · simp only [polyToLPoly_cons, hcont]; ring
    · simp only [polyToLPoly_cons, ih]; ring
    · have heq : e₁ = e₂ := by omega
      subst heq
      simp only [polyToLPoly_cons, Nat.cast_add, hcont]; ring

theorem polyToLPoly_add (p q : SparsePoly) :
    polyToLPoly (polyAdd p q) = polyToLPoly p + polyToLPoly q := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyToLPoly_nil]
  | cons hd tl ih =>
    rcases hd with ⟨e₁, n₁⟩
    rw [polyAdd, polyToLPoly_mergeStep e₁ n₁ (polyAdd tl) (polyToLPoly tl) ih q, polyToLPoly_cons]

theorem polyToLPoly_shift (w : ℤ) (p : SparsePoly) :
    polyToLPoly (polyShift w p) = qPow w * polyToLPoly p := by
  induction p with
  | nil => simp [polyShift, polyToLPoly]
  | cons h t ih =>
    rcases h with ⟨e, n⟩
    simp only [polyShift, List.map_cons, polyToLPoly_cons] at ih ⊢
    rw [ih, show e + w = w + e by omega, qPow_add]
    ring

theorem coeff_polyToLPoly (p : SparsePoly) (e : ℤ) :
    (polyToLPoly p).coeff e = (polyCoeff p e : ℤ) := by
  induction p with
  | nil => simp [polyToLPoly, polyCoeff]
  | cons h t ih =>
    rcases h with ⟨e₀, n₀⟩
    rw [polyToLPoly_cons, coeff_add_LPoly, coeff_natCast_mul_LPoly, coeff_qPow, ih]
    unfold polyCoeff
    simp only [List.filter_cons]
    by_cases he : e₀ = e
    · subst he; simp
    · have hbeq : (e₀ == e) = false := beq_false_of_ne he
      simp [he, hbeq]

theorem evalOne_polyToLPoly (p : SparsePoly) :
    evalOne (polyToLPoly p) = (polyTotal p : ℤ) := by
  induction p with
  | nil => simp [polyToLPoly, polyTotal]
  | cons h t ih =>
    rcases h with ⟨e, n⟩
    rw [polyToLPoly_cons, map_add, map_mul, evalOne_qPow, mul_one, ih]
    simp [polyTotal]

theorem coeff_polyToLPoly_eq_zero_of_lt {p : SparsePoly} {eMin s : ℤ}
    (hmin : ∀ x ∈ p, x.2 ≠ 0 → eMin ≤ x.1) (hs : s < eMin) :
    (polyToLPoly p).coeff s = 0 := by
  rw [coeff_polyToLPoly]
  suffices h : polyCoeff p s = 0 by simp [h]
  unfold polyCoeff
  rw [List.sum_eq_zero_iff_forall_eq_nat]
  intro n hn
  rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
  rw [List.mem_filter] at hx
  have hxs : x.1 = s := by simpa using hx.2
  by_contra hne
  have := hmin x hx.1 hne
  omega

/-! ## Exact Board Generating Polynomial & Verified DP Engine -/

/-- Exact mathematical `ψ`-generating polynomial `∑_{T : Tiling B} q^(T.psi)` of any board `B`. -/
def boardPsiPoly (B : Board) : LPoly :=
  ∑ T : Tiling B, qPow T.psi

theorem boardPsiPoly_empty : boardPsiPoly ∅ = 1 := by
  unfold boardPsiPoly
  let T₀ : Tiling ∅ :=
    { doms := ∅
      subset_board := fun _ h => by simp at h
      pairwise_disjoint := fun _ h => by simp at h
      biUnion_eq := by simp }
  have huniv : (Finset.univ : Finset (Tiling ∅)) = {T₀} := by
    ext T
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext d
    simp only [T₀, Finset.notMem_empty, iff_false]
    intro hd
    have hne : d.cells.Nonempty := by cases d <;> simp [Domino.cells]
    rcases hne with ⟨p, hp⟩
    exact Finset.notMem_empty p (T.subset_board d hd hp)
  rw [huniv, Finset.sum_singleton]
  simp [T₀, Tiling.psi, qPow_zero]

theorem evalOne_boardPsiPoly (B : Board) :
    evalOne (boardPsiPoly B) = (Fintype.card (Tiling B) : ℤ) := by
  unfold boardPsiPoly
  rw [map_sum]
  simp [evalOne_qPow]

theorem coeff_boardPsiPoly (B : Board) (s : ℤ) :
    (boardPsiPoly B).coeff s =
      (((Finset.univ : Finset (Tiling B)).filter fun T : Tiling B => T.psi = s).card : ℤ) := by
  unfold boardPsiPoly
  rw [coeff_sum_LPoly]
  have hcongr : ∀ T : Tiling B, (qPow T.psi).coeff s = if T.psi = s then 1 else 0 :=
    fun T => coeff_qPow T.psi s
  rw [Finset.sum_congr rfl fun T _ => hcongr T, Finset.card_filter]
  simp

/-- Core geometric recurrence for `boardPsiPoly` at the column-major minimum cell `p = (r, c)` of `B`. -/
theorem boardPsiPoly_split_min {B : Board} {r c : ℕ}
    (hp : (r, c) ∈ B)
    (hmin : ∀ q ∈ B, q = (r, c) ∨ cellLt (r, c) q = true) :
    boardPsiPoly B =
      (if (r + 1, c) ∈ B then
          qPow (Domino.vert r c).vertWeight * boardPsiPoly (B \ (Domino.vert r c).cells)
        else 0) +
      (if (r, c + 1) ∈ B then
          boardPsiPoly (B \ (Domino.horiz r c).cells)
        else 0) := by
  unfold boardPsiPoly
  let Sv := (Finset.univ : Finset (Tiling B)).filter (fun T => Domino.vert r c ∈ T.doms)
  let Sh := (Finset.univ : Finset (Tiling B)).filter (fun T => Domino.horiz r c ∈ T.doms)
  have hdisj : Disjoint Sv Sh := by
    rw [Finset.disjoint_left]; intro T hv hh
    have hv' := (Finset.mem_filter.mp hv).2
    have hh' := (Finset.mem_filter.mp hh).2
    have heq := T.eq_of_mem_cells (p := (r, c)) hv' hh' (by simp [Domino.cells]) (by simp [Domino.cells])
    cases heq
  have hunion : (Finset.univ : Finset (Tiling B)) = Sv ∪ Sh := by
    ext T
    simp only [Sv, Sh, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases T.exists_unique_cover hp with ⟨d, ⟨hd, hpd⟩, _⟩
    have hd_cases := domino_eq_horiz_or_vert_of_min hpd fun q hq => hmin q (T.subset_board d hd hq)
    rcases hd_cases with rfl | rfl
    · exact Or.inl hd
    · exact Or.inr hd
  rw [hunion, Finset.sum_union hdisj]
  -- Helper for summing over `{T : Tiling B | d ∈ T.doms}`
  have hpart : ∀ (d : Domino),
      (∑ T ∈ (Finset.univ : Finset (Tiling B)).filter (fun T => d ∈ T.doms), qPow T.psi) =
      if d.cells ⊆ B then qPow d.vertWeight * ∑ T' : Tiling (B \ d.cells), qPow T'.psi else 0 := by
    intro d
    by_cases hsub : d.cells ⊆ B
    · simp only [hsub, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_bij (fun T hT => T.removeDomino d (Finset.mem_filter.mp hT).2)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro T₁ hT₁ T₂ hT₂ hEq
        have h1 := (Finset.mem_filter.mp hT₁).2
        have h2 := (Finset.mem_filter.mp hT₂).2
        ext d'
        by_cases hd' : d' = d
        · subst hd'; exact iff_of_true h1 h2
        · have hm := congrArg (fun S : Tiling (B \ d.cells) => d' ∈ S.doms) hEq
          simpa [Tiling.removeDomino, Finset.mem_erase, hd'] using hm
      · intro T' _
        refine ⟨Tiling.addDomino d hsub T', ?_, ?_⟩
        · simp [Tiling.addDomino]
        · ext d'
          simp only [Tiling.removeDomino, Tiling.addDomino, Finset.mem_erase, Finset.mem_insert]
          have hnot := Tiling.notMem_doms_of_disjoint_board d T'
          constructor
          · rintro ⟨hne, rfl | hm⟩
            · exact absurd rfl hne
            · exact hm
          · intro hm
            exact ⟨fun h => hnot (h ▸ hm), Or.inr hm⟩
      · intro T hT
        have hd := (Finset.mem_filter.mp hT).2
        have hpsi : T.psi = d.vertWeight + (T.removeDomino d hd).psi := by
          unfold Tiling.psi Tiling.removeDomino
          dsimp only
          rw [Finset.add_sum_erase T.doms Domino.vertWeight hd]
        rw [hpsi, qPow_add]
    · simp only [hsub, ↓reduceIte]
      refine Finset.sum_eq_zero fun T hT => ?_
      exact absurd (T.subset_board d (Finset.mem_filter.mp hT).2) hsub
  have hv_sub : (Domino.vert r c).cells ⊆ B ↔ (r + 1, c) ∈ B := by
    simp [Domino.cells, Finset.insert_subset_iff, hp]
  have hh_sub : (Domino.horiz r c).cells ⊆ B ↔ (r, c + 1) ∈ B := by
    simp [Domino.cells, Finset.insert_subset_iff, hp]
  have hvw : (Domino.horiz r c).vertWeight = 0 := rfl
  rw [hpart (Domino.vert r c), hpart (Domino.horiz r c)]
  simp only [hv_sub, hh_sub, hvw, qPow_zero, one_mul]

end

/-- DP state map: list of `(sortedFrontier, sparsePoly)` pairs. -/
abbrev StateMap := List (List (ℕ × ℕ) × SparsePoly)

/-- Insert `(front, poly)` into `StateMap`, merging polynomials on matching frontiers. -/
def mapInsert (front : List (ℕ × ℕ)) (poly : SparsePoly) : StateMap → StateMap
  | [] => [(front, poly)]
  | (f, p) :: rest =>
    match frontCmp front f with
    | .lt => (front, poly) :: (f, p) :: rest
    | .eq => (f, polyAdd poly p) :: rest
    | .gt => (f, p) :: mapInsert front poly rest

/-- Advance one `(front, poly)` state across the current minimum cell `p = (r, c)` with
remaining suffix `rest'`. -/
def dpStepEntry (p : ℕ × ℕ) (rest' : List (ℕ × ℕ)) (front : List (ℕ × ℕ)) (poly : SparsePoly)
    (acc : StateMap) : StateMap :=
  match front with
  | q :: front' =>
    if q == p then
      mapInsert front' poly acc
    else
      let acc1 :=
        if memSorted (p.1 + 1, p.2) rest' && !memSorted (p.1 + 1, p.2) front then
          mapInsert (frontInsert (p.1 + 1, p.2) front)
            (polyShift (Domino.vert p.1 p.2).vertWeight poly) acc
        else acc
      if memSorted (p.1, p.2 + 1) rest' && !memSorted (p.1, p.2 + 1) front then
        mapInsert (frontInsert (p.1, p.2 + 1) front) poly acc1
      else acc1
  | [] =>
    let acc1 :=
      if memSorted (p.1 + 1, p.2) rest' then
        mapInsert [(p.1 + 1, p.2)]
          (polyShift (Domino.vert p.1 p.2).vertWeight poly) acc
      else acc
    if memSorted (p.1, p.2 + 1) rest' then
      mapInsert [(p.1, p.2 + 1)] poly acc1
    else acc1

/-- Process one cell `p` over an entire `StateMap`. -/
def dpStep (p : ℕ × ℕ) (rest' : List (ℕ × ℕ)) : StateMap → StateMap
  | [] => []
  | (f, poly) :: M => dpStepEntry p rest' f poly (dpStep p rest' M)

/-- Run the cell-by-cell transfer-matrix DP over `rest`. -/
def dpRun : List (ℕ × ℕ) → StateMap → StateMap
  | [], M => M
  | p :: rest', M => dpRun rest' (dpStep p rest' M)

/-- Extract the combined final polynomial from the terminal `StateMap`. -/
def collectPoly : StateMap → SparsePoly
  | [] => []
  | (_, poly) :: M => polyAdd poly (collectPoly M)

/-- Complete pure-kernel transfer-matrix DP computing the exact `ψ`-generating polynomial
of the board given by a column-major cell list `cells`. -/
def dpPoly (cells : List (ℕ × ℕ)) : SparsePoly :=
  collectPoly (dpRun cells [([], [(0, 1)])])

noncomputable section

/-- Semantic evaluation of a `StateMap` relative to remaining suffix `rest`. -/
def mapEval (rest : List (ℕ × ℕ)) (M : StateMap) : LPoly :=
  (M.map fun x => polyToLPoly x.2 * boardPsiPoly (rest.toFinset \ x.1.toFinset)).sum

/-- Invariant on a `StateMap`: every frontier is strictly sorted and contained in `rest`. -/
def MapValid (rest : List (ℕ × ℕ)) (M : StateMap) : Prop :=
  ∀ x ∈ M, StrictSorted x.1 ∧ x.1.toFinset ⊆ rest.toFinset

theorem mapEval_mapInsert (rest : List (ℕ × ℕ)) (front : List (ℕ × ℕ)) (poly : SparsePoly)
    (M : StateMap) :
    mapEval rest (mapInsert front poly M) =
      polyToLPoly poly * boardPsiPoly (rest.toFinset \ front.toFinset) + mapEval rest M := by
  induction M with
  | nil => simp [mapInsert, mapEval]
  | cons h t ih =>
    rcases h with ⟨f, p⟩
    unfold mapInsert
    cases hcmp : frontCmp front f with
    | lt => simp [mapEval]
    | eq =>
      have hfeq : front = f := eq_of_frontCmp_eq hcmp
      subst hfeq
      simp only [mapEval, List.map_cons, List.sum_cons, polyToLPoly_add]
      ring
    | gt =>
      simp only [mapEval, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; ring

theorem mapValid_mapInsert {rest : List (ℕ × ℕ)} {front : List (ℕ × ℕ)} {poly : SparsePoly}
    {M : StateMap} (hf : StrictSorted front) (hsub : front.toFinset ⊆ rest.toFinset)
    (hM : MapValid rest M) : MapValid rest (mapInsert front poly M) := by
  induction M with
  | nil =>
    intro x hx
    simp only [mapInsert, List.mem_singleton] at hx
    subst hx; exact ⟨hf, hsub⟩
  | cons h t ih =>
    rcases h with ⟨f, p⟩
    have hh : StrictSorted f ∧ f.toFinset ⊆ rest.toFinset := hM (f, p) List.mem_cons_self
    have ht : MapValid rest t := fun x hx => hM x (List.mem_cons_of_mem _ hx)
    unfold mapInsert
    cases frontCmp front f with
    | lt =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hf, hsub⟩
      · exact hM x hx
    | eq =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hh
      · exact ht x hx
    | gt =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hh
      · exact ih ht x hx

private theorem dpStepEntry_spec {p : ℕ × ℕ} {rest' : List (ℕ × ℕ)}
    (hsorted : StrictSorted (p :: rest'))
    {front : List (ℕ × ℕ)} {poly : SparsePoly} {acc : StateMap}
    (hf : StrictSorted front) (hsub : front.toFinset ⊆ (p :: rest').toFinset)
    (hacc : MapValid rest' acc) :
    MapValid rest' (dpStepEntry p rest' front poly acc) ∧
    mapEval rest' (dpStepEntry p rest' front poly acc) =
      polyToLPoly poly * boardPsiPoly ((p :: rest').toFinset \ front.toFinset) +
        mapEval rest' acc := by
  have hp_lt : ∀ q ∈ rest', cellLt p q = true := (List.pairwise_cons.mp hsorted).1
  have hrest_sorted : StrictSorted rest' := (List.pairwise_cons.mp hsorted).2
  have hp_notMem_rest' : p ∉ rest' := fun h => by
    have := hp_lt p h; rw [cellLt_irrefl] at this; cases this
  -- Common proof for the uncovered case (`p ∉ front`)
  have huncov : p ∉ front →
      let acc1 :=
        if memSorted (p.1 + 1, p.2) rest' && !memSorted (p.1 + 1, p.2) front then
          mapInsert (frontInsert (p.1 + 1, p.2) front)
            (polyShift (Domino.vert p.1 p.2).vertWeight poly) acc
        else acc
      let res :=
        if memSorted (p.1, p.2 + 1) rest' && !memSorted (p.1, p.2 + 1) front then
          mapInsert (frontInsert (p.1, p.2 + 1) front) poly acc1
        else acc1
      MapValid rest' res ∧
      mapEval rest' res =
        polyToLPoly poly * boardPsiPoly ((p :: rest').toFinset \ front.toFinset) +
          mapEval rest' acc := by
    intro hp_notMem_front acc1 res
    have hsub' : front.toFinset ⊆ rest'.toFinset := by
      intro x hx
      have hx' := hsub hx
      rw [List.toFinset_cons, Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact absurd (List.mem_toFinset.mp hx) hp_notMem_front
      · exact hx'
    let Bcur := (p :: rest').toFinset \ front.toFinset
    have hpB : p ∈ Bcur := by
      simp [Bcur, hp_notMem_front]
    have hminB : ∀ q ∈ Bcur, q = p ∨ cellLt p q = true := by
      intro q hq
      have hq' := (Finset.mem_sdiff.mp hq).1
      rw [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hq'
      rcases hq' with rfl | hq'
      · exact Or.inl rfl
      · exact Or.inr (hp_lt q hq')
    have hsplit := boardPsiPoly_split_min (B := Bcur) (r := p.1) (c := p.2) hpB hminB
    have hB_vert_mem : (p.1 + 1, p.2) ∈ Bcur ↔ (p.1 + 1, p.2) ∈ rest' ∧ (p.1 + 1, p.2) ∉ front := by
      simp only [Bcur, Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
      have hne : (p.1 + 1, p.2) ≠ p := by intro h; have := congrArg Prod.fst h; omega
      simp [hne]
    have hB_horiz_mem : (p.1, p.2 + 1) ∈ Bcur ↔ (p.1, p.2 + 1) ∈ rest' ∧ (p.1, p.2 + 1) ∉ front := by
      simp only [Bcur, Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
      have hne : (p.1, p.2 + 1) ≠ p := by intro h; have := congrArg Prod.snd h; omega
      simp [hne]
    have hcond_v : (memSorted (p.1 + 1, p.2) rest' && !memSorted (p.1 + 1, p.2) front) = true ↔
        (p.1 + 1, p.2) ∈ Bcur := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        memSorted_eq_true_iff hrest_sorted, memSorted_eq_true_iff hf, hB_vert_mem]
    have hcond_h : (memSorted (p.1, p.2 + 1) rest' && !memSorted (p.1, p.2 + 1) front) = true ↔
        (p.1, p.2 + 1) ∈ Bcur := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        memSorted_eq_true_iff hrest_sorted, memSorted_eq_true_iff hf, hB_horiz_mem]
    have hsdiff_eq : ∀ q : ℕ × ℕ, q ≠ p →
        Bcur \ {p, q} = rest'.toFinset \ (frontInsert q front).toFinset := by
      intro q hqp
      ext x
      simp only [Bcur, Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert,
        Finset.mem_singleton, List.mem_toFinset, toFinset_frontInsert]
      constructor
      · rintro ⟨⟨rfl | hx, hxf⟩, hnot⟩
        · exfalso; exact hnot (Or.inl rfl)
        · exact ⟨hx, fun h => by rcases h with rfl | hxf' <;> tauto⟩
      · rintro ⟨hx, hnot⟩
        refine ⟨⟨Or.inr hx, fun hxf => hnot (Or.inr hxf)⟩, ?_⟩
        rintro (rfl | rfl)
        · exact hp_notMem_rest' hx
        · exact hnot (Or.inl rfl)
    have hacc1_valid : MapValid rest' acc1 := by
      dsimp only [acc1]
      split_ifs with hv
      · have hvm := hB_vert_mem.mp (hcond_v.mp hv)
        refine mapValid_mapInsert (strictSorted_frontInsert hf) ?_ hacc
        rw [toFinset_frontInsert, Finset.insert_subset_iff]
        exact ⟨List.mem_toFinset.mpr hvm.1, hsub'⟩
      · exact hacc
    have hres_valid : MapValid rest' res := by
      dsimp only [res]
      split_ifs with hh
      · have hhm := hB_horiz_mem.mp (hcond_h.mp hh)
        refine mapValid_mapInsert (strictSorted_frontInsert hf) ?_ hacc1_valid
        rw [toFinset_frontInsert, Finset.insert_subset_iff]
        exact ⟨List.mem_toFinset.mpr hhm.1, hsub'⟩
      · exact hacc1_valid
    have hacc1_eval : mapEval rest' acc1 =
        (if (p.1 + 1, p.2) ∈ Bcur then
            polyToLPoly poly *
              (qPow (Domino.vert p.1 p.2).vertWeight * boardPsiPoly (Bcur \ (Domino.vert p.1 p.2).cells))
          else 0) + mapEval rest' acc := by
      dsimp only [acc1]
      by_cases hv : (p.1 + 1, p.2) ∈ Bcur
      · have hv' := hcond_v.mpr hv
        simp only [hv', hv, ↓reduceIte]
        rw [mapEval_mapInsert, polyToLPoly_shift]
        have hcells : Bcur \ (Domino.vert p.1 p.2).cells =
            rest'.toFinset \ (frontInsert (p.1 + 1, p.2) front).toFinset := by
          have : (Domino.vert p.1 p.2).cells = {p, (p.1 + 1, p.2)} := by simp [Domino.cells]
          rw [this]
          exact hsdiff_eq (p.1 + 1, p.2) (by intro h; have := congrArg Prod.fst h; omega)
        rw [hcells]; ring
      · have hv' : (memSorted (p.1 + 1, p.2) rest' && !memSorted (p.1 + 1, p.2) front) = false :=
          Bool.eq_false_iff.mpr fun h => hv (hcond_v.mp h)
        simp [hv', hv]
    have hres_eval : mapEval rest' res =
        (if (p.1, p.2 + 1) ∈ Bcur then
            polyToLPoly poly * boardPsiPoly (Bcur \ (Domino.horiz p.1 p.2).cells)
          else 0) + mapEval rest' acc1 := by
      dsimp only [res]
      by_cases hh : (p.1, p.2 + 1) ∈ Bcur
      · have hh' := hcond_h.mpr hh
        simp only [hh', hh, ↓reduceIte]
        rw [mapEval_mapInsert]
        have hcells : Bcur \ (Domino.horiz p.1 p.2).cells =
            rest'.toFinset \ (frontInsert (p.1, p.2 + 1) front).toFinset := by
          have : (Domino.horiz p.1 p.2).cells = {p, (p.1, p.2 + 1)} := by simp [Domino.cells]
          rw [this]
          exact hsdiff_eq (p.1, p.2 + 1) (by intro h; have := congrArg Prod.snd h; omega)
        rw [hcells]
      · have hh' : (memSorted (p.1, p.2 + 1) rest' && !memSorted (p.1, p.2 + 1) front) = false :=
          Bool.eq_false_iff.mpr fun h => hh (hcond_h.mp h)
        simp [hh', hh]
    refine ⟨hres_valid, ?_⟩
    rw [hres_eval, hacc1_eval, hsplit, mul_add]
    split_ifs <;> ring
  cases front with
  | nil =>
    have h1 := huncov (by simp)
    simpa [dpStepEntry, memSorted, frontInsert] using h1
  | cons q front' =>
    rw [StrictSorted, List.pairwise_cons] at hf
    by_cases hqp : q = p
    · subst q
      have hp_not_f' : p ∉ front' := fun h => by
        have := hf.1 p h; rw [cellLt_irrefl] at this; cases this
      have hsub' : front'.toFinset ⊆ rest'.toFinset := by
        intro x hx
        have hx' := hsub (by rw [List.toFinset_cons]; exact Finset.mem_insert_of_mem hx)
        rw [List.toFinset_cons, Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact absurd (List.mem_toFinset.mp hx) hp_not_f'
        · exact hx'
      have hsdiff : (p :: rest').toFinset \ (p :: front').toFinset =
          rest'.toFinset \ front'.toFinset := by
        ext x
        simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
        constructor
        · rintro ⟨rfl | hx, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · exact ⟨hx, fun h => hnot (Or.inr h)⟩
        · rintro ⟨hx, hnot⟩
          refine ⟨Or.inr hx, ?_⟩
          rintro (rfl | h)
          · exact hp_notMem_rest' hx
          · exact hnot h
      unfold dpStepEntry
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨mapValid_mapInsert hf.2 hsub' hacc, ?_⟩
      rw [mapEval_mapInsert, hsdiff]
    · have hp_not_f : p ∉ q :: front' := by
        intro hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hqp rfl
        · have hq_in : q ∈ (p :: rest').toFinset := hsub (by simp)
          rw [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hq_in
          rcases hq_in with hq_eq | hq_rest
          · exact hqp hq_eq
          · have hlt1 : cellLt p q = true := hp_lt q hq_rest
            have hlt2 : cellLt q p = true := hf.1 p hmem'
            have hfalse := cellLt_asym hlt1
            rw [hlt2] at hfalse; cases hfalse
      have hbeq : (q == p) = false := beq_false_of_ne hqp
      unfold dpStepEntry
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact huncov hp_not_f

private theorem dpStep_spec {p : ℕ × ℕ} {rest' : List (ℕ × ℕ)}
    (hsorted : StrictSorted (p :: rest')) {M : StateMap} (hM : MapValid (p :: rest') M) :
    MapValid rest' (dpStep p rest' M) ∧
    mapEval rest' (dpStep p rest' M) = mapEval (p :: rest') M := by
  induction M with
  | nil =>
    refine ⟨fun _ h => by simp [dpStep] at h, by simp [dpStep, mapEval]⟩
  | cons h t ih =>
    rcases h with ⟨front, poly⟩
    have hf : StrictSorted front ∧ front.toFinset ⊆ (p :: rest').toFinset :=
      hM (front, poly) List.mem_cons_self
    have ht : MapValid (p :: rest') t := fun x hx => hM x (List.mem_cons_of_mem _ hx)
    rcases ih ht with ⟨hvalid_t, heval_t⟩
    rcases dpStepEntry_spec hsorted hf.1 hf.2 hvalid_t with ⟨hvalid, heval⟩
    refine ⟨hvalid, ?_⟩
    simp only [dpStep]
    rw [heval, heval_t]
    simp [mapEval]

private theorem dpRun_spec (rest : List (ℕ × ℕ)) (hsorted : StrictSorted rest)
    (M : StateMap) (hM : MapValid rest M) :
    mapEval [] (dpRun rest M) = mapEval rest M := by
  induction rest generalizing M with
  | nil => rfl
  | cons p rest' ih =>
    rcases dpStep_spec hsorted hM with ⟨hvalid, heval⟩
    exact (ih (List.pairwise_cons.mp hsorted).2 (dpStep p rest' M) hvalid).trans heval

private theorem polyToLPoly_collectPoly (M : StateMap) :
    polyToLPoly (collectPoly M) = mapEval [] M := by
  induction M with
  | nil => simp [collectPoly, polyToLPoly, mapEval]
  | cons h t ih =>
    rcases h with ⟨f, poly⟩
    simp only [collectPoly, polyToLPoly_add, ih, mapEval, List.map_cons, List.sum_cons,
      List.toFinset_nil, Finset.empty_sdiff, boardPsiPoly_empty, mul_one]

/-- **Main Soundness & Completeness Theorem for `dpPoly`**:
For any strictly column-major sorted list of cells `cells`,
`polyToLPoly (dpPoly cells) = ∑ T : Tiling cells.toFinset, qPow T.psi`. -/
theorem polyToLPoly_dpPoly {cells : List (ℕ × ℕ)} (hsorted : StrictSorted cells) :
    polyToLPoly (dpPoly cells) = boardPsiPoly cells.toFinset := by
  unfold dpPoly
  rw [polyToLPoly_collectPoly, dpRun_spec cells hsorted [([], [(0, 1)])]]
  · simp [mapEval, polyToLPoly_one]
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨by simp [StrictSorted], by simp⟩

/-- **Universal Young-Board Rank-Count Extraction Theorem**:
For any Young board `B` given by a strictly sorted column-major list `cells`, if `eMin` is the
minimum exponent with nonzero coefficient in `dpPoly cells`, then `dpPoly cells` directly yields
the exact tiling count `Fintype.card (Tiling B)` and every flip-rank count `tilingRankCount B k`. -/
theorem youngBoard_dp_rankCounts
    {B : Board} (hY : IsYoungBoard B) (cells : List (ℕ × ℕ))
    (hsorted : StrictSorted cells) (hcells : cells.toFinset = B)
    (eMin : ℤ) (M : ℕ)
    (hmin_pos : 0 < polyCoeff (dpPoly cells) eMin)
    (hmin_lb : ∀ x ∈ dpPoly cells, x.2 ≠ 0 → eMin ≤ x.1) :
    Fintype.card (Tiling B) = polyTotal (dpPoly cells) ∧
    (∀ k : ℕ, tilingRankCount B k = polyCoeff (dpPoly cells) (eMin + (k : ℤ))) ∧
    rankCountList B M =
      List.ofFn (fun k : Fin (M + 1) => polyCoeff (dpPoly cells) (eMin + (k.val : ℤ))) := by
  have hpoly : polyToLPoly (dpPoly cells) = boardPsiPoly B := by
    rw [← hcells]; exact polyToLPoly_dpPoly hsorted
  have hcard : Fintype.card (Tiling B) = polyTotal (dpPoly cells) := by
    have h1 := congrArg evalOne hpoly
    rw [evalOne_polyToLPoly, evalOne_boardPsiPoly] at h1
    omega
  have hcoeff_eq : ∀ s : ℤ,
      ((Finset.univ : Finset (Tiling B)).filter fun T : Tiling B => T.psi = s).card =
        polyCoeff (dpPoly cells) s := by
    intro s
    have h1 := congrArg (fun f : LPoly => f.coeff s) hpoly
    rw [coeff_polyToLPoly, coeff_boardPsiPoly] at h1
    omega
  -- Extract existence of a tiling with `T.psi = eMin`, hence `Nonempty (Tiling B)`
  have hex_min : ∃ T : Tiling B, T.psi = eMin := by
    have hpos : 0 < ((Finset.univ : Finset (Tiling B)).filter fun T : Tiling B => T.psi = eMin).card := by
      rw [hcoeff_eq eMin]; exact hmin_pos
    rcases Finset.card_pos.mp hpos with ⟨T, hT⟩
    exact ⟨T, (Finset.mem_filter.mp hT).2⟩
  have hne : Nonempty (Tiling B) := let ⟨T, _⟩ := hex_min; ⟨T⟩
  -- Every tiling has `eMin ≤ T.psi`
  have hall_ge : ∀ T : Tiling B, eMin ≤ T.psi := by
    intro T
    by_contra hlt
    have h0 : (boardPsiPoly B).coeff T.psi = 0 := by
      rw [← hpoly]
      exact coeff_polyToLPoly_eq_zero_of_lt hmin_lb (by omega)
    rw [coeff_boardPsiPoly] at h0
    have hpos : 0 < ((Finset.univ : Finset (Tiling B)).filter fun S : Tiling B => S.psi = T.psi).card :=
      Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
  -- By Thurston's theorem (`young_unique_minimal_and_graded`), `B` has a unique minimal tiling `T₀`
  obtain ⟨T₀, hminT₀, huniqT₀, _, hpathT₀⟩ := young_unique_minimal_and_graded hY hne
  have hT₀_psi : T₀.psi = eMin := by
    rcases hex_min with ⟨T₁, hT₁⟩
    have h1 : eMin ≤ T₀.psi := hall_ge T₀
    have h2 : T₀.psi ≤ T₁.psi := (hpathT₀ T₁).2
    omega
  have hrank : ∀ k : ℕ, tilingRankCount B k = polyCoeff (dpPoly cells) (eMin + (k : ℤ)) := by
    intro k
    rw [tilingRankCount_eq_card_psi hY hminT₀ k, hT₀_psi, hcoeff_eq]
  refine ⟨hcard, hrank, ?_⟩
  unfold rankCountList
  apply List.ext_getElem <;> simp only [List.length_ofFn, List.getElem_ofFn]
  intro i _ _
  exact hrank i

end

/-! ## Column-Major Cell Lists for Rectangles and Young Diagrams -/

/-- Column-major cell list of `rectBoard m n`: columns `0..n-1`, rows `0..m-1`. -/
def rectBoardCells (m n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun c => (List.range m).map fun r => (r, c)

theorem mem_rectBoardCells (m n : ℕ) (p : ℕ × ℕ) :
    p ∈ rectBoardCells m n ↔ p ∈ rectBoard m n := by
  rcases p with ⟨r, c⟩
  simp only [rectBoardCells, List.mem_flatMap, List.mem_range, List.mem_map, mem_rectBoard]
  constructor
  · rintro ⟨c', hc', r', hr', hEq⟩
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨hr', hc'⟩
  · rintro ⟨hr, hc⟩
    exact ⟨c, hc, r, hr, rfl⟩

theorem toFinset_rectBoardCells (m n : ℕ) :
    (rectBoardCells m n).toFinset = rectBoard m n := by
  ext p; rw [List.mem_toFinset, mem_rectBoardCells]

theorem strictSorted_rectBoardCells (m n : ℕ) : StrictSorted (rectBoardCells m n) := by
  unfold StrictSorted rectBoardCells
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro c _
    rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ List.pairwise_lt_range
    intro r₁ r₂ hlt
    exact (cellLt_iff (r₁, c) (r₂, c)).mpr (Or.inr ⟨rfl, hlt⟩)
  · refine List.Pairwise.imp ?_ List.pairwise_lt_range
    intro c₁ c₂ hlt a ha b hb
    rcases List.mem_map.mp ha with ⟨r₁, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨r₂, _, rfl⟩
    exact (cellLt_iff (r₁, c₁) (r₂, c₂)).mpr (Or.inl hlt)

/-- Column-major cell list of `youngBoard parts` (for any weakly decreasing `parts`):
columns `0 .. parts.headD 0 - 1`, rows `0 .. colHeight c - 1`. -/
def youngBoardCells (parts : List ℕ) : List (ℕ × ℕ) :=
  let maxC := parts.foldl max 0
  (List.range maxC).flatMap fun c =>
    (List.range parts.length).filterMap fun r =>
      if c < parts.getD r 0 then some (r, c) else none

private theorem le_foldl_max : ∀ (l : List ℕ) (acc x : ℕ), x ∈ l → x ≤ l.foldl max acc := by
  intro l
  induction l with
  | nil => intro _ _ h; simp at h
  | cons a t ih =>
    intro acc x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · have hacc : ∀ (l' : List ℕ) (m : ℕ), m ≤ l'.foldl max m := by
        intro l'
        induction l' with
        | nil => intro m; exact le_rfl
        | cons b s ihs =>
          intro m; simp only [List.foldl_cons]
          exact le_trans (le_max_left m b) (ihs (max m b))
      exact le_trans (le_max_right acc x) (hacc t (max acc x))
    · exact ih (max acc a) x hx

theorem mem_youngBoardCells (parts : List ℕ) (p : ℕ × ℕ) :
    p ∈ youngBoardCells parts ↔ p ∈ youngBoard parts := by
  rcases p with ⟨r, c⟩
  simp only [youngBoardCells, List.mem_flatMap, List.mem_range, List.mem_filterMap, mem_youngBoard]
  constructor
  · rintro ⟨c', _, r', hr', hopt⟩
    split_ifs at hopt with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hopt
    rcases hopt with ⟨rfl, rfl⟩
    exact ⟨hr', hc⟩
  · rintro ⟨hr, hc⟩
    have hget : parts.getD r 0 = parts[r] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
      rfl
    have hlt_max : c < parts.foldl max 0 := by
      have hle := le_foldl_max parts 0 parts[r] (List.getElem_mem hr)
      omega
    have hc' : c < parts[r]?.getD 0 := by rwa [← List.getD_eq_getElem?_getD]
    exact ⟨c, hlt_max, r, hr, by simp [hc']⟩

theorem toFinset_youngBoardCells (parts : List ℕ) :
    (youngBoardCells parts).toFinset = youngBoard parts := by
  ext p; rw [List.mem_toFinset, mem_youngBoardCells]

theorem strictSorted_youngBoardCells (parts : List ℕ) : StrictSorted (youngBoardCells parts) := by
  unfold StrictSorted youngBoardCells
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro c _
    have hpw : ∀ l : List ℕ, l.Pairwise (· < ·) →
        (l.filterMap fun r => if c < parts.getD r 0 then some (r, c) else none).Pairwise
          (fun a b => cellLt a b = true) := by
      intro l hl
      induction l with
      | nil => simp
      | cons r t ih =>
        rw [List.pairwise_cons] at hl
        simp only [List.filterMap_cons]
        split_ifs
        · rw [List.pairwise_cons]
          refine ⟨?_, ih hl.2⟩
          intro y hy
          rcases List.mem_filterMap.mp hy with ⟨r', hr', hopt⟩
          split_ifs at hopt
          simp only [Option.some.injEq] at hopt
          subst hopt
          exact (cellLt_iff (r, c) (r', c)).mpr (Or.inr ⟨rfl, hl.1 r' hr'⟩)
        · exact ih hl.2
    exact hpw (List.range parts.length) List.pairwise_lt_range
  · refine List.Pairwise.imp ?_ List.pairwise_lt_range
    intro c₁ c₂ hlt a ha b hb
    rcases List.mem_filterMap.mp ha with ⟨r₁, _, hopt₁⟩
    rcases List.mem_filterMap.mp hb with ⟨r₂, _, hopt₂⟩
    split_ifs at hopt₁
    split_ifs at hopt₂
    simp only [Option.some.injEq] at hopt₁ hopt₂
    subst hopt₁; subst hopt₂
    exact (cellLt_iff (r₁, c₁) (r₂, c₂)).mpr (Or.inl hlt)

/-- Any weakly decreasing list of row lengths defines a downward-closed Young board. -/
theorem isYoungBoard_youngBoard_of_antitone {parts : List ℕ} (hanti : parts.Pairwise (· ≥ ·)) :
    IsYoungBoard (youngBoard parts) := by
  refine isYoungBoard_youngBoard fun i j hij hj => ?_
  have hi : i < parts.length := lt_of_le_of_lt hij hj
  have hget_i : parts.getD i 0 = parts[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hget_j : parts.getD j 0 = parts[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  rw [hget_i, hget_j]
  rcases lt_or_eq_of_le hij with hlt | rfl
  · exact List.pairwise_iff_getElem.mp hanti i j hi hj hlt
  · exact le_rfl

/-! ## Verified Tiling Enumerator & Exact Up-Flip Edge Counter (Small Boards) -/

/-- Total number of directed up-flip edges `(T₁, T₂)` in the flip graph of `B`. -/
noncomputable def upFlipCount (B : Board) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Tiling B × Tiling B)).filter fun p => UpFlip B p.1 p.2).card

/-- Whether a `2 × 2` block with lower-left corner `(r, c)` can undergo an up-flip in `T`. -/
def canUpFlipAt {B : Board} (T : Tiling B) (r c : ℕ) : Bool :=
  if isBlue r c then decide (hPair r c ⊆ T.doms) else decide (vPair r c ⊆ T.doms)

/-- Exact up-flip count from a tiling `T` equals the number of valid `2 × 2` up-flip sites in `B`. -/
theorem upFlipCount_eq_sum_sites (B : Board) :
    upFlipCount B = ∑ T : Tiling B, (B.filter fun p => canUpFlipAt T p.1 p.2 = true).card := by
  classical
  unfold upFlipCount
  have hprod : ((Finset.univ : Finset (Tiling B × Tiling B)).filter fun p => UpFlip B p.1 p.2).card =
      ∑ T : Tiling B, ((Finset.univ : Finset (Tiling B)).filter fun T' => UpFlip B T T').card := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.card_filter]
  rw [hprod]
  refine Finset.sum_congr rfl fun T _ => ?_
  -- Bijection between valid up-flip sites `(r, c) ∈ B` and out-neighbors `T'` of `T`
  symm
  refine Finset.card_bij
    (fun p hp =>
      have hcan : canUpFlipAt T p.1 p.2 = true := (Finset.mem_filter.mp hp).2
      if hb : isBlue p.1 p.2 then
        T.flipHtoV p.1 p.2 (by simp only [canUpFlipAt, hb, ↓reduceIte, decide_eq_true_eq] at hcan; exact hcan)
      else
        T.flipVtoH p.1 p.2 (by simp only [canUpFlipAt, hb, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcan; exact hcan))
    ?_ ?_ ?_
  · intro p hp
    have hcan : canUpFlipAt T p.1 p.2 = true := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨p.1, p.2, ?_⟩
    unfold UpFlipAt
    by_cases hb : isBlue p.1 p.2
    · simp only [hb, ↓reduceDIte, ↓reduceIte]
      have hsub : hPair p.1 p.2 ⊆ T.doms := by
        simpa [canUpFlipAt, hb] using hcan
      exact ⟨hsub, rfl⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
      have hsub : vPair p.1 p.2 ⊆ T.doms := by
        simpa [canUpFlipAt, hb] using hcan
      exact ⟨hsub, rfl⟩
  · -- Injectivity: `T.doms \ T'.doms` uniquely recovers `(r, c)`!
    intro p₁ hp₁ p₂ hp₂ hEq
    have hcan₁ : canUpFlipAt T p₁.1 p₁.2 = true := (Finset.mem_filter.mp hp₁).2
    have hcan₂ : canUpFlipAt T p₂.1 p₂.2 = true := (Finset.mem_filter.mp hp₂).2
    have hsdiff_eq : ∀ (p : ℕ × ℕ) (hcan : canUpFlipAt T p.1 p.2 = true),
        T.doms \ (if hb : isBlue p.1 p.2 then
            T.flipHtoV p.1 p.2 (by simp only [canUpFlipAt, hb, ↓reduceIte, decide_eq_true_eq] at hcan; exact hcan)
          else
            T.flipVtoH p.1 p.2 (by simp only [canUpFlipAt, hb, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcan; exact hcan)).doms =
        if isBlue p.1 p.2 then hPair p.1 p.2 else vPair p.1 p.2 := by
      intro p hcan
      by_cases hb : isBlue p.1 p.2
      · simp only [hb, ↓reduceDIte, ↓reduceIte, Tiling.flipHtoV, Tiling.replaceBlock]
        have hsub : hPair p.1 p.2 ⊆ T.doms := by simpa [canUpFlipAt, hb] using hcan
        ext d
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hdT, hnot⟩
          by_contra hnotH
          exact hnot (Or.inl ⟨hdT, hnotH⟩)
        · intro hdH
          refine ⟨hsub hdH, ?_⟩
          rintro (⟨_, hnotH⟩ | hdV)
          · exact hnotH hdH
          · exact Finset.disjoint_left.mp (hPair_disjoint_vPair p.1 p.2) hdH hdV
      · simp only [hb, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Tiling.flipVtoH, Tiling.replaceBlock]
        have hsub : vPair p.1 p.2 ⊆ T.doms := by simpa [canUpFlipAt, hb] using hcan
        ext d
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hdT, hnot⟩
          by_contra hnotV
          exact hnot (Or.inl ⟨hdT, hnotV⟩)
        · intro hdV
          refine ⟨hsub hdV, ?_⟩
          rintro (⟨_, hnotV⟩ | hdH)
          · exact hnotV hdV
          · exact Finset.disjoint_left.mp (hPair_disjoint_vPair p.1 p.2) hdH hdV
    have hset : (if isBlue p₁.1 p₁.2 then hPair p₁.1 p₁.2 else vPair p₁.1 p₁.2) =
        (if isBlue p₂.1 p₂.2 then hPair p₂.1 p₂.2 else vPair p₂.1 p₂.2) := by
      rw [← hsdiff_eq p₁ hcan₁, ← hsdiff_eq p₂ hcan₂, hEq]
    rcases p₁ with ⟨r₁, c₁⟩
    rcases p₂ with ⟨r₂, c₂⟩
    dsimp only at hset
    by_cases hb1 : isBlue r₁ c₁ <;> by_cases hb2 : isBlue r₂ c₂
    · simp only [hb1, hb2, ↓reduceIte] at hset
      have h1 : Domino.horiz r₁ c₁ ∈ hPair r₂ c₂ := hset ▸ by simp [hPair]
      have h2 : Domino.horiz (r₁ + 1) c₁ ∈ hPair r₂ c₂ := hset ▸ by simp [hPair]
      simp only [hPair, Finset.mem_insert, Finset.mem_singleton, Domino.horiz.injEq] at h1 h2
      ext <;> omega
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hset
      have h1 : Domino.horiz r₁ c₁ ∈ vPair r₂ c₂ := hset ▸ by simp [hPair]
      simp [vPair] at h1
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hset
      have h1 : Domino.vert r₁ c₁ ∈ hPair r₂ c₂ := hset ▸ by simp [vPair]
      simp [hPair] at h1
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hset
      have h1 : Domino.vert r₁ c₁ ∈ vPair r₂ c₂ := hset ▸ by simp [vPair]
      have h2 : Domino.vert r₁ (c₁ + 1) ∈ vPair r₂ c₂ := hset ▸ by simp [vPair]
      simp only [vPair, Finset.mem_insert, Finset.mem_singleton, Domino.vert.injEq] at h1 h2
      ext <;> omega
  · -- Surjectivity
    intro T' hT'
    rcases (Finset.mem_filter.mp hT').2 with ⟨r, c, hrc⟩
    unfold UpFlipAt at hrc
    by_cases hb : isBlue r c
    · simp only [hb, ↓reduceIte] at hrc
      have hmemB : (r, c) ∈ B :=
        T.subset_board (Domino.horiz r c) (hrc.1 (by simp [hPair])) (by simp [Domino.cells])
      refine ⟨(r, c), Finset.mem_filter.mpr ⟨hmemB, by simp [canUpFlipAt, hb, hrc.1]⟩, ?_⟩
      simp only [hb, ↓reduceDIte]
      exact Tiling.ext hrc.2.symm
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hrc
      have hmemB : (r, c) ∈ B :=
        T.subset_board (Domino.vert r c) (hrc.1 (by simp [vPair])) (by simp [Domino.cells])
      refine ⟨(r, c), Finset.mem_filter.mpr ⟨hmemB, by simp [canUpFlipAt, hb, hrc.1]⟩, ?_⟩
      simp only [hb, Bool.false_eq_true, ↓reduceDIte]
      exact Tiling.ext hrc.2.symm

/-- Verified backtracking tiling enumerator for small boards (returns exact list of `List Domino`
representations with no duplicates). -/
def enumTilingsAux : List (ℕ × ℕ) → List (ℕ × ℕ) → List (List Domino)
  | [], _ => [[]]
  | p :: rest', front =>
    match front with
    | q :: front' =>
      if q == p then enumTilingsAux rest' front'
      else
        let lv :=
          if memSorted (p.1 + 1, p.2) rest' && !memSorted (p.1 + 1, p.2) front then
            (enumTilingsAux rest' (frontInsert (p.1 + 1, p.2) front)).map
              (Domino.vert p.1 p.2 :: ·)
          else []
        let lh :=
          if memSorted (p.1, p.2 + 1) rest' && !memSorted (p.1, p.2 + 1) front then
            (enumTilingsAux rest' (frontInsert (p.1, p.2 + 1) front)).map
              (Domino.horiz p.1 p.2 :: ·)
          else []
        lv ++ lh
    | [] =>
      let lv :=
        if memSorted (p.1 + 1, p.2) rest' then
          (enumTilingsAux rest' [(p.1 + 1, p.2)]).map (Domino.vert p.1 p.2 :: ·)
        else []
      let lh :=
        if memSorted (p.1, p.2 + 1) rest' then
          (enumTilingsAux rest' [(p.1, p.2 + 1)]).map (Domino.horiz p.1 p.2 :: ·)
        else []
      lv ++ lh

def enumTilings (cells : List (ℕ × ℕ)) : List (List Domino) :=
  enumTilingsAux cells []

/-- Count up-flip sites on a raw `List Domino` representation of a tiling. -/
def listCanUpFlipAt (doms : List Domino) (r c : ℕ) : Bool :=
  if isBlue r c then
    doms.elem (Domino.horiz r c) && doms.elem (Domino.horiz (r + 1) c)
  else
    doms.elem (Domino.vert r c) && doms.elem (Domino.vert r (c + 1))

/-- Computable total up-flip count over all enumerated tilings of `cells`. -/
def computeUpFlipCount (cells : List (ℕ × ℕ)) : ℕ :=
  ((enumTilings cells).map fun doms =>
    (cells.filter fun p => listCanUpFlipAt doms p.1 p.2).length).sum

private theorem doms_cast {B₁ B₂ : Board} (h : B₁ = B₂) (T : Tiling B₁) :
    (h ▸ T).doms = T.doms := by
  subst h; rfl

/-- Exact soundness & completeness of `enumTilingsAux`:
the enumerated domino lists map bijectively (via `List.toFinset`) onto `Tiling (rest \ front)`. -/
private theorem enumTilingsAux_bijective (rest : List (ℕ × ℕ)) (hsorted : StrictSorted rest)
    (front : List (ℕ × ℕ)) (hf : StrictSorted front) (hsub : front.toFinset ⊆ rest.toFinset) :
    ((enumTilingsAux rest front).map List.toFinset).Nodup ∧
    ∀ S : Finset Domino, S ∈ (enumTilingsAux rest front).map List.toFinset ↔
      ∃ T : Tiling (rest.toFinset \ front.toFinset), T.doms = S := by
  induction rest generalizing front with
  | nil =>
    simp only [enumTilingsAux, List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_self, true_and, List.mem_singleton, List.toFinset_nil]
    intro S
    constructor
    · rintro rfl
      refine ⟨{ doms := ∅
                subset_board := fun _ h => by simp at h
                pairwise_disjoint := fun _ h => by simp at h
                biUnion_eq := by simp }, rfl⟩
    · rintro ⟨T, rfl⟩
      ext d
      simp only [Finset.notMem_empty, iff_false]
      intro hd
      have hne : d.cells.Nonempty := by cases d <;> simp [Domino.cells]
      rcases hne with ⟨p, hp⟩
      exact Finset.notMem_empty p (by simpa using T.subset_board d hd hp)
  | cons p rest' ih =>
    have hp_lt : ∀ q ∈ rest', cellLt p q = true := (List.pairwise_cons.mp hsorted).1
    have hrest_sorted : StrictSorted rest' := (List.pairwise_cons.mp hsorted).2
    have hp_notMem_rest' : p ∉ rest' := fun h => by
      have := hp_lt p h; rw [cellLt_irrefl] at this; cases this
    have huncov : p ∉ front →
        let lv :=
          if memSorted (p.1 + 1, p.2) rest' && !memSorted (p.1 + 1, p.2) front then
            (enumTilingsAux rest' (frontInsert (p.1 + 1, p.2) front)).map
              (Domino.vert p.1 p.2 :: ·)
          else []
        let lh :=
          if memSorted (p.1, p.2 + 1) rest' && !memSorted (p.1, p.2 + 1) front then
            (enumTilingsAux rest' (frontInsert (p.1, p.2 + 1) front)).map
              (Domino.horiz p.1 p.2 :: ·)
          else []
        ((lv ++ lh).map List.toFinset).Nodup ∧
        ∀ S : Finset Domino, S ∈ (lv ++ lh).map List.toFinset ↔
          ∃ T : Tiling ((p :: rest').toFinset \ front.toFinset), T.doms = S := by
      intro hp_notMem_front lv lh
      have hsub' : front.toFinset ⊆ rest'.toFinset := by
        intro x hx
        have hx' := hsub hx
        rw [List.toFinset_cons, Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact absurd (List.mem_toFinset.mp hx) hp_notMem_front
        · exact hx'
      let Bcur := (p :: rest').toFinset \ front.toFinset
      have hpB : p ∈ Bcur := by simp [Bcur, hp_notMem_front]
      have hminB : ∀ q ∈ Bcur, q = p ∨ cellLt p q = true := by
        intro q hq
        have hq' := (Finset.mem_sdiff.mp hq).1
        rw [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hq'
        rcases hq' with rfl | hq'
        · exact Or.inl rfl
        · exact Or.inr (hp_lt q hq')
      have hB_mem : ∀ q : ℕ × ℕ, q ≠ p →
          (q ∈ Bcur ↔ q ∈ rest' ∧ q ∉ front) := by
        intro q hqp
        simp [Bcur, hqp]
      have hsdiff_eq : ∀ q : ℕ × ℕ, q ≠ p →
          Bcur \ {p, q} = rest'.toFinset \ (frontInsert q front).toFinset := by
        intro q hqp
        ext x
        simp only [Bcur, Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert,
          Finset.mem_singleton, List.mem_toFinset, toFinset_frontInsert]
        constructor
        · rintro ⟨⟨rfl | hx, hxf⟩, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · exact ⟨hx, fun h => by rcases h with rfl | hxf' <;> tauto⟩
        · rintro ⟨hx, hnot⟩
          refine ⟨⟨Or.inr hx, fun hxf => hnot (Or.inr hxf)⟩, ?_⟩
          rintro (rfl | rfl)
          · exact hp_notMem_rest' hx
          · exact hnot (Or.inl rfl)
      -- Helper for one branch (`d = vert` or `d = horiz` covering `{p, q}`)
      have hbranch : ∀ (d : Domino) (q : ℕ × ℕ) (hqp : q ≠ p) (hdcells : d.cells = {p, q}),
          let L := if memSorted q rest' && !memSorted q front then
            (enumTilingsAux rest' (frontInsert q front)).map (d :: ·) else []
          (L.map List.toFinset).Nodup ∧
          ∀ S : Finset Domino, S ∈ L.map List.toFinset ↔
            ∃ T : Tiling Bcur, T.doms = S ∧ d ∈ T.doms := by
        intro d q hqp hdcells L
        have hcond : (memSorted q rest' && !memSorted q front) = true ↔ q ∈ Bcur := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            memSorted_eq_true_iff hrest_sorted, memSorted_eq_true_iff hf, hB_mem q hqp]
        have hsub_iff : d.cells ⊆ Bcur ↔ q ∈ Bcur := by
          rw [hdcells]; simp [Finset.insert_subset_iff, hpB]
        by_cases hqB : q ∈ Bcur
        · have hcond' := hcond.mpr hqB
          have hq_rest : q ∈ rest' := ((hB_mem q hqp).mp hqB).1
          have hsub_ins : (frontInsert q front).toFinset ⊆ rest'.toFinset := by
            rw [toFinset_frontInsert, Finset.insert_subset_iff]
            exact ⟨List.mem_toFinset.mpr hq_rest, hsub'⟩
          rcases ih hrest_sorted (frontInsert q front) (strictSorted_frontInsert hf) hsub_ins with
            ⟨hnodup_sub, hiff_sub⟩
          have hL : L = (enumTilingsAux rest' (frontInsert q front)).map (d :: ·) := by
            simp [L, hcond']
          have hmap_eq : L.map List.toFinset =
              ((enumTilingsAux rest' (frontInsert q front)).map List.toFinset).map (insert d) := by
            rw [hL, List.map_map, List.map_map]
            congr 1
            funext x; simp [List.toFinset_cons]
          have hboard_eq : Bcur \ d.cells = rest'.toFinset \ (frontInsert q front).toFinset := by
            rw [hdcells]; exact hsdiff_eq q hqp
          have hnotMem_d : ∀ S ∈ (enumTilingsAux rest' (frontInsert q front)).map List.toFinset,
              d ∉ S := by
            intro S hS
            rcases (hiff_sub S).mp hS with ⟨T', rfl⟩
            let T'' : Tiling (Bcur \ d.cells) := hboard_eq.symm ▸ T'
            have hnot := Tiling.notMem_doms_of_disjoint_board d T''
            rwa [doms_cast hboard_eq.symm T'] at hnot
          refine ⟨?_, ?_⟩
          · rw [hmap_eq]
            refine (List.nodup_map_iff_inj_on hnodup_sub).mpr ?_
            intro S₁ hS₁ S₂ hS₂ hEq
            have h1 := hnotMem_d S₁ hS₁
            have h2 := hnotMem_d S₂ hS₂
            have her := congrArg (fun X : Finset Domino => X.erase d) hEq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using her
          · intro S
            rw [hmap_eq, List.mem_map]
            constructor
            · rintro ⟨S', hS', rfl⟩
              rcases (hiff_sub S').mp hS' with ⟨T', rfl⟩
              let T'' : Tiling (Bcur \ d.cells) := hboard_eq.symm ▸ T'
              refine ⟨Tiling.addDomino d (hsub_iff.mpr hqB) T'', ?_, ?_⟩
              · simp only [Tiling.addDomino, T'', doms_cast hboard_eq.symm T']
              · simp [Tiling.addDomino]
            · rintro ⟨T, rfl, hdT⟩
              let T' : Tiling (Bcur \ d.cells) := T.removeDomino d hdT
              let T'' : Tiling (rest'.toFinset \ (frontInsert q front).toFinset) := hboard_eq ▸ T'
              refine ⟨T'.doms, (hiff_sub T'.doms).mpr ⟨T'', doms_cast hboard_eq T'⟩, ?_⟩
              exact Finset.insert_erase hdT
        · have hcond' : (memSorted q rest' && !memSorted q front) = false :=
            Bool.eq_false_iff.mpr fun h => hqB (hcond.mp h)
          have hL : L = [] := by simp [L, hcond']
          rw [hL]
          refine ⟨by simp, fun S => ?_⟩
          simp only [List.map_nil, List.not_mem_nil, false_iff, not_exists, not_and]
          intro T _ hdT
          have hsubB : d.cells ⊆ Bcur := T.subset_board d hdT
          exact hqB (hsub_iff.mp hsubB)
      have hv_branch := hbranch (Domino.vert p.1 p.2) (p.1 + 1, p.2)
        (by intro h; have := congrArg Prod.fst h; omega) (by simp [Domino.cells])
      have hh_branch := hbranch (Domino.horiz p.1 p.2) (p.1, p.2 + 1)
        (by intro h; have := congrArg Prod.snd h; omega) (by simp [Domino.cells])
      refine ⟨?_, ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨hv_branch.1, hh_branch.1, ?_⟩
        intro S hSv T hTh hST
        subst hST
        rcases (hv_branch.2 S).mp hSv with ⟨T₁, rfl, hv₁⟩
        rcases (hh_branch.2 T₁.doms).mp hTh with ⟨T₂, hEq, hh₂⟩
        have hh₁ : Domino.horiz p.1 p.2 ∈ T₁.doms := hEq ▸ hh₂
        have heq := T₁.eq_of_mem_cells (p := p) hv₁ hh₁ (by simp [Domino.cells]) (by simp [Domino.cells])
        cases heq
      · intro S
        rw [List.map_append, List.mem_append, hv_branch.2 S, hh_branch.2 S]
        constructor
        · rintro (⟨T, rfl, _⟩ | ⟨T, rfl, _⟩) <;> exact ⟨T, rfl⟩
        · rintro ⟨T, rfl⟩
          rcases T.exists_unique_cover hpB with ⟨d, ⟨hd, hpd⟩, _⟩
          have hd_cases := domino_eq_horiz_or_vert_of_min hpd fun q hq => hminB q (T.subset_board d hd hq)
          rcases hd_cases with rfl | rfl
          · exact Or.inl ⟨T, rfl, hd⟩
          · exact Or.inr ⟨T, rfl, hd⟩
    cases front with
    | nil =>
      simpa [enumTilingsAux, memSorted, frontInsert] using huncov (by simp)
    | cons q front' =>
      rw [StrictSorted, List.pairwise_cons] at hf
      by_cases hqp : q = p
      · subst q
        have hp_not_f' : p ∉ front' := fun h => by
          have := hf.1 p h; rw [cellLt_irrefl] at this; cases this
        have hsub' : front'.toFinset ⊆ rest'.toFinset := by
          intro x hx
          have hx' := hsub (by rw [List.toFinset_cons]; exact Finset.mem_insert_of_mem hx)
          rw [List.toFinset_cons, Finset.mem_insert] at hx'
          rcases hx' with rfl | hx'
          · exact absurd (List.mem_toFinset.mp hx) hp_not_f'
          · exact hx'
        have hsdiff : (p :: rest').toFinset \ (p :: front').toFinset =
            rest'.toFinset \ front'.toFinset := by
          ext x
          simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
          constructor
          · rintro ⟨rfl | hx, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact ⟨hx, fun h => hnot (Or.inr h)⟩
          · rintro ⟨hx, hnot⟩
            refine ⟨Or.inr hx, ?_⟩
            rintro (rfl | h)
            · exact hp_notMem_rest' hx
            · exact hnot h
        unfold enumTilingsAux
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [hsdiff]
        exact ih hrest_sorted front' hf.2 hsub'
      · have hp_not_f : p ∉ q :: front' := by
          intro hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact hqp rfl
          · have hq_in : q ∈ (p :: rest').toFinset := hsub (by simp)
            rw [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hq_in
            rcases hq_in with hq_eq | hq_rest
            · exact hqp hq_eq
            · have hlt1 : cellLt p q = true := hp_lt q hq_rest
              have hlt2 : cellLt q p = true := hf.1 p hmem'
              have hfalse := cellLt_asym hlt1
              rw [hlt2] at hfalse; cases hfalse
        have hbeq : (q == p) = false := beq_false_of_ne hqp
        unfold enumTilingsAux
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact huncov hp_not_f

private theorem list_map_sum_eq_toFinset_sum {α : Type*} [DecidableEq α]
    (l : List α) (f : α → ℕ) (hl : l.Nodup) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa [List.mem_toFinset] using hl.1), ih hl.2]

private theorem strictSorted_nodup {l : List (ℕ × ℕ)} (hl : StrictSorted l) : l.Nodup :=
  List.Pairwise.imp (fun h => cellLt_ne h) hl

/-- **Soundness & Completeness of `computeUpFlipCount`**:
For any strictly sorted column-major list `cells` with `cells.toFinset = B`,
`upFlipCount B = computeUpFlipCount cells`. -/
theorem upFlipCount_eq_computeUpFlipCount {B : Board} {cells : List (ℕ × ℕ)}
    (hsorted : StrictSorted cells) (hcells : cells.toFinset = B) :
    upFlipCount B = computeUpFlipCount cells := by
  rw [upFlipCount_eq_sum_sites B]
  rcases enumTilingsAux_bijective cells hsorted [] (by simp [StrictSorted]) (by simp) with
    ⟨hnodup, hiff⟩
  have hB_eq : cells.toFinset \ ([] : List (ℕ × ℕ)).toFinset = B := by
    simp [hcells]
  have hcells_nodup : cells.Nodup := strictSorted_nodup hsorted
  -- Helper: site count on `doms` equals site count on `T` when `doms.toFinset = T.doms`
  have hsite_eq : ∀ (doms : List Domino) (T : Tiling B), doms.toFinset = T.doms →
      (cells.filter fun p => listCanUpFlipAt doms p.1 p.2).length =
      (B.filter fun p => canUpFlipAt T p.1 p.2 = true).card := by
    intro doms T hdoms
    have hpred : ∀ p : ℕ × ℕ, listCanUpFlipAt doms p.1 p.2 = canUpFlipAt T p.1 p.2 := by
      intro ⟨r, c⟩
      unfold listCanUpFlipAt canUpFlipAt
      have helem : ∀ d : Domino, doms.elem d = true ↔ d ∈ T.doms := by
        intro d
        simp only [List.elem_eq_mem, decide_eq_true_eq, ← List.mem_toFinset, hdoms]
      by_cases hb : isBlue r c
      · simp only [hb, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true, helem, helem, decide_eq_true_eq]
        simp [hPair, Finset.insert_subset_iff]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true, helem, helem, decide_eq_true_eq]
        simp [vPair, Finset.insert_subset_iff]
    have hfilt_nodup : (cells.filter fun p => listCanUpFlipAt doms p.1 p.2).Nodup :=
      hcells_nodup.filter _
    rw [← List.toFinset_card_of_nodup hfilt_nodup]
    congr 1
    ext p
    simp [← hcells, hpred]
  -- Convert `computeUpFlipCount` from `List.sum` over `enumTilings` to `Finset.sum` over `Tiling B`
  let fS : Finset Domino → ℕ := fun S =>
    (B.filter fun p =>
      if isBlue p.1 p.2 then decide (hPair p.1 p.2 ⊆ S) else decide (vPair p.1 p.2 ⊆ S)).card
  have hcomp : computeUpFlipCount cells =
      (((enumTilings cells).map List.toFinset).map fS).sum := by
    unfold computeUpFlipCount enumTilings
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun doms hdoms => ?_
    have hmem : doms.toFinset ∈ (enumTilingsAux cells []).map List.toFinset :=
      List.mem_map.mpr ⟨doms, hdoms, rfl⟩
    rcases (hiff doms.toFinset).mp hmem with ⟨T', hT'⟩
    let T : Tiling B := hB_eq ▸ T'
    have hdomT : T.doms = doms.toFinset := (doms_cast hB_eq T').trans hT'
    rw [hsite_eq doms T hdomT.symm]
    dsimp only [Function.comp_apply, fS, canUpFlipAt]
    simp only [hdomT]
  rw [hcomp]
  unfold enumTilings
  rw [list_map_sum_eq_toFinset_sum _ fS hnodup]
  refine Finset.sum_bij (fun T _ => T.doms) ?_ ?_ ?_ ?_
  · intro T _
    rw [List.mem_toFinset]
    exact (hiff T.doms).mpr ⟨hB_eq.symm ▸ T, doms_cast hB_eq.symm T⟩
  · intro T₁ _ T₂ _ hEq
    exact Tiling.ext hEq
  · intro S hS
    rw [List.mem_toFinset] at hS
    rcases (hiff S).mp hS with ⟨T', rfl⟩
    exact ⟨hB_eq ▸ T', Finset.mem_univ _, doms_cast hB_eq T'⟩
  · intro T _
    rfl

end DominoFlips
