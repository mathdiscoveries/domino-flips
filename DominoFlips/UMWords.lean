/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DominoFlips.GeneratingFunction

public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SimpRw

/-!
# UM-Words, Signed-Matching Cancellation, Reflection Involution, and Width-3 Unimodality
(Phase 4 Theorems 3, 4, 5 & Checker's Addition A1)

Formalizes the complete Phase 4 proof of rank-symmetry and rank-unimodality for every
`3 × 2k` (and transposed `2k × 3`) rectangular domino flip lattice (`k ≥ 1`):

- **Theorem 3 (`D_eq_admissible_umwords`)**: Exact signed-matching path model `SignedMatching m`
  and least-trigger sign-reversing involution showing that for every `k ≥ 1`,
  `D k = ∑ y ∈ W_k, q^(endHeight y)` over admissible UM-words of length `2k - 1`.
- **Theorem 4 (`D_diff_eq_eventFree`, `D_block_decomp`)**: Reflection involution `phi`
  (events `A, B, T, T'`) on `W_k` (`k ≥ 2`) proving `a_j - a_{j+1} = f_{k,j}` (count of
  event-free admissible words ending at `j`), characterization by all five clauses of `SatisfiesCond14`
  (`eventFree_iff_conditions`), and `D k = ∑_{j < 2k} f_{k,j} [2j + 1]`.
- **Theorem 5 (`width3_block_decomp`, `width3_rank_symmetric`, `width3_rank_unimodal`,
  `width3_transposed_rank_symmetric`, `width3_transposed_rank_unimodal`)**: Unconditional
  rank-symmetry and rank-unimodality of actual domino tiling flip-ranks on `rectBoard 3 (2 * k)`
  and `rectBoard (2 * k) 3` for every `k ≥ 1`.
- **Checker's Addition A1 (`eventFreeCount_pos`)**: Strict positivity `f_{k,j} > 0` for
  `k = 4` and every `k ≥ 6`, `0 ≤ j < 2k`, implying strict decrease of the coefficients of `D_k`
  away from exponent `0`.
-/

@[expose] public section

namespace DominoFlips

/-! ## Step Words (`UM-Words`) and Admissibility -/

/-- A UM-step word of length `m` (0-indexed): even positions (`0, 2, 4, ...`, i.e., 1-indexed odd)
are U-steps in `{-1, +1}`; odd positions (`1, 3, 5, ...`, i.e., 1-indexed even) are M-steps in
`{-1, 0, +1}`. For `m = 2k - 1`, these are the UM-words of size `k`. -/
@[ext]
structure StepWord (m : ℕ) where
  val : Fin m → Tri
  even_nonzero : ∀ p : Fin m, p.val % 2 = 0 → val p ≠ .zero
  deriving DecidableEq

/-- UM-word of size `k` (length `2k - 1`). -/
abbrev UMWord (k : ℕ) := StepWord (2 * k - 1)

instance instFintypeStepWord (m : ℕ) : Fintype (StepWord m) :=
  Fintype.ofEquiv
    { f : Fin m → Tri // ∀ p : Fin m, p.val % 2 = 0 → f p ≠ .zero }
    { toFun := fun ⟨f, hf⟩ => ⟨f, hf⟩
      invFun := fun y => ⟨y.val, y.even_nonzero⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }

/-- Prefix height `H_r(y) = ∑_{i < r} y_i` (so `H_0 = 0` and `H_{p+1} = H_p + y_p`). -/
def StepWord.prefixHeight {m : ℕ} (y : StepWord m) (r : ℕ) : ℤ :=
  ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < r), (y.val i).toInt

/-- Final height `H_m(y)` of a step word of length `m`. -/
def StepWord.endHeight {m : ℕ} (y : StepWord m) : ℤ :=
  y.prefixHeight m

theorem StepWord.prefixHeight_zero {m : ℕ} (y : StepWord m) : y.prefixHeight 0 = 0 := by
  unfold StepWord.prefixHeight
  have : (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < 0) = ∅ := by
    ext i; simp
  rw [this, Finset.sum_empty]

theorem StepWord.prefixHeight_succ {m : ℕ} (y : StepWord m) {r : ℕ} (hr : r < m) :
    y.prefixHeight (r + 1) = y.prefixHeight r + (y.val ⟨r, hr⟩).toInt := by
  unfold StepWord.prefixHeight
  have hfilt : (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < r + 1) =
      insert ⟨r, hr⟩ ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < r)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨r, hr⟩ : Fin m) ∉
      (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < r) := by
    simp
  rw [hfilt, Finset.sum_insert hnot, add_comm]

theorem StepWord.prefixHeight_congr {m : ℕ} {y z : StepWord m} {r : ℕ}
    (h : ∀ i : Fin m, i.val < r → y.val i = z.val i) :
    y.prefixHeight r = z.prefixHeight r := by
  unfold StepWord.prefixHeight
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_filter.mp hi).2]

/-- A step word `y` is **admissible** when:
- no peak `(+1, -1)` starts at height `≥ 0`, and
- no valley `(-1, +1)` starts at height `≤ -1`. -/
def StepWord.Admissible {m : ℕ} (y : StepWord m) : Prop :=
  ∀ p : ℕ, ∀ hp : p + 1 < m,
    ¬ (y.val ⟨p, by omega⟩ = .pos ∧ y.val ⟨p + 1, hp⟩ = .neg ∧ 0 ≤ y.prefixHeight p) ∧
    ¬ (y.val ⟨p, by omega⟩ = .neg ∧ y.val ⟨p + 1, hp⟩ = .pos ∧ y.prefixHeight p ≤ -1)

instance decidableAdmissible {m : ℕ} (y : StepWord m) : Decidable y.Admissible := by
  have hiff : y.Admissible ↔
      ∀ p : Fin m, ∀ hp : p.val + 1 < m,
        ¬ (y.val p = .pos ∧ y.val ⟨p.val + 1, hp⟩ = .neg ∧ 0 ≤ y.prefixHeight p.val) ∧
        ¬ (y.val p = .neg ∧ y.val ⟨p.val + 1, hp⟩ = .pos ∧ y.prefixHeight p.val ≤ -1) := by
    constructor
    · intro h p hp; exact h p.val hp
    · intro h p hp; exact h ⟨p, by omega⟩ hp
  exact decidable_of_iff' _ hiff

/-! ## Theorem 3: Signed-Matching Path Model and Least-Trigger Involution -/

/-- Whether vertex `j : Fin m` is covered by an edge `{i, i + 1}` with `i ∈ edges`. -/
def isCovered {m : ℕ} (edges : Finset (Fin m)) (j : Fin m) : Prop :=
  j ∈ edges ∨ ∃ i ∈ edges, i.val + 1 = j.val

instance instDecidableIsCovered {m : ℕ} (edges : Finset (Fin m)) (j : Fin m) :
    Decidable (isCovered edges j) :=
  inferInstanceAs (Decidable (j ∈ edges ∨ ∃ i ∈ edges, i.val + 1 = j.val))

/-- A signed matching pair `(M, y)` on `0, ..., m - 1`:
`edges` is a set of left endpoints `i` representing disjoint edges `{i, i + 1}` (`i + 1 < m`);
covered vertices carry dummy value `.zero`; uncovered even vertices carry `.pos` or `.neg`. -/
@[ext]
structure SignedMatching (m : ℕ) where
  edges : Finset (Fin m)
  edges_lt : ∀ i ∈ edges, i.val + 1 < m
  edges_disjoint : ∀ i ∈ edges, ∀ j ∈ edges, i.val + 1 ≠ j.val
  val : Fin m → Tri
  val_covered : ∀ j : Fin m, isCovered edges j → val j = .zero
  val_even_uncovered : ∀ j : Fin m, ¬ isCovered edges j → j.val % 2 = 0 → val j ≠ .zero
  deriving DecidableEq

instance instFintypeSignedMatching (m : ℕ) : Fintype (SignedMatching m) :=
  Fintype.ofEquiv
    { p : Finset (Fin m) × (Fin m → Tri) //
      (∀ i ∈ p.1, i.val + 1 < m) ∧
      (∀ i ∈ p.1, ∀ j ∈ p.1, i.val + 1 ≠ j.val) ∧
      (∀ j : Fin m, isCovered p.1 j → p.2 j = .zero) ∧
      (∀ j : Fin m, ¬ isCovered p.1 j → j.val % 2 = 0 → p.2 j ≠ .zero) }
    { toFun := fun ⟨⟨e, v⟩, h1, h2, h3, h4⟩ => ⟨e, h1, h2, v, h3, h4⟩
      invFun := fun M => ⟨⟨M.edges, M.val⟩, M.edges_lt, M.edges_disjoint, M.val_covered,
        M.val_even_uncovered⟩
      left_inv := fun ⟨⟨_, _⟩, _, _, _, _⟩ => rfl
      right_inv := fun _ => rfl }

/-- Prefix sum `h_r(M)` of `val` over positions `< r` (covered positions have value `0`). -/
def SignedMatching.prefixSum {m : ℕ} (M : SignedMatching m) (r : ℕ) : ℤ :=
  ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j : Fin m => j.val < r), (M.val j).toInt

/-- Total sum of `val` over all positions `0 .. m - 1`. -/
def SignedMatching.totalSum {m : ℕ} (M : SignedMatching m) : ℤ :=
  ∑ j : Fin m, (M.val j).toInt

theorem SignedMatching.prefixSum_full {m : ℕ} (M : SignedMatching m) :
    M.prefixSum m = M.totalSum := by
  unfold SignedMatching.prefixSum SignedMatching.totalSum
  have hfilt : (Finset.univ : Finset (Fin m)).filter (fun j : Fin m => j.val < m) = Finset.univ := by
    ext j; simp
  rw [hfilt]

theorem SignedMatching.prefixSum_succ {m : ℕ} (M : SignedMatching m) {r : ℕ} (hr : r < m) :
    M.prefixSum (r + 1) = M.prefixSum r + (M.val ⟨r, hr⟩).toInt := by
  unfold SignedMatching.prefixSum
  have hfilt : (Finset.univ : Finset (Fin m)).filter (fun j : Fin m => j.val < r + 1) =
      insert ⟨r, hr⟩ ((Finset.univ : Finset (Fin m)).filter (fun j : Fin m => j.val < r)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨r, hr⟩ : Fin m) ∉
      (Finset.univ : Finset (Fin m)).filter (fun j : Fin m => j.val < r) := by simp
  rw [hfilt, Finset.sum_insert hnot, add_comm]

noncomputable section

/-- Signed weight `(-1)^|edges| * q^(totalSum M)` in `LPoly`. -/
def SignedMatching.weight {m : ℕ} (M : SignedMatching m) : LPoly :=
  ((-1 : LPoly) ^ M.edges.card) * qPow M.totalSum

/-- Total signed-matching generating polynomial `E_m` on `0 .. m - 1`. -/
def E (m : ℕ) : LPoly :=
  ∑ M : SignedMatching m, M.weight

/-- Parity-dependent single-vertex weight: `u` at even index (`0, 2, ...`), `u + 1` at odd index. -/
def stepWeight (idx : ℕ) : LPoly :=
  if idx % 2 = 0 then uPoly else uPoly + 1

theorem E_zero : E 0 = 1 := by
  unfold E
  let M₀ : SignedMatching 0 :=
    { edges := ∅
      edges_lt := fun _ h => by simp at h
      edges_disjoint := fun _ h => by simp at h
      val := fun j => Fin.elim0 j
      val_covered := fun j => Fin.elim0 j
      val_even_uncovered := fun j => Fin.elim0 j }
  have huniv : (Finset.univ : Finset (SignedMatching 0)) = {M₀} := by
    ext M
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext j
    · exact Fin.elim0 j
    · exact Fin.elim0 j
  rw [huniv, Finset.sum_singleton]
  simp [M₀, SignedMatching.weight, SignedMatching.totalSum, qPow_zero]

theorem E_one : E 1 = uPoly := by
  unfold E
  let Mpos : SignedMatching 1 :=
    { edges := ∅
      edges_lt := fun _ h => by simp at h
      edges_disjoint := fun _ h => by simp at h
      val := fun _ => .pos
      val_covered := fun _ h => by rcases h with h | ⟨_, h, _⟩ <;> simp at h
      val_even_uncovered := fun _ _ _ => by decide }
  let Mneg : SignedMatching 1 :=
    { edges := ∅
      edges_lt := fun _ h => by simp at h
      edges_disjoint := fun _ h => by simp at h
      val := fun _ => .neg
      val_covered := fun _ h => by rcases h with h | ⟨_, h, _⟩ <;> simp at h
      val_even_uncovered := fun _ _ _ => by decide }
  have hne : Mpos ≠ Mneg := by
    intro h
    have hv := congrArg (fun M : SignedMatching 1 => M.val ⟨0, by omega⟩) h
    cases hv
  have huniv : (Finset.univ : Finset (SignedMatching 1)) = {Mpos, Mneg} := by
    ext M
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hempty : M.edges = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      have := M.edges_lt i hi
      omega
    have hnz : M.val ⟨0, by omega⟩ ≠ .zero :=
      M.val_even_uncovered ⟨0, by omega⟩
        (by rw [hempty]; rintro (h | ⟨_, h, _⟩) <;> simp at h) (by decide)
    cases hv : M.val ⟨0, by omega⟩ with
    | zero => exact absurd hv hnz
    | pos =>
      left
      ext j
      · simp [hempty, Mpos]
      · have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hj, hv]
    | neg =>
      right
      ext j
      · simp [hempty, Mneg]
      · have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hj, hv]
  rw [huniv, Finset.sum_pair hne]
  simp [Mpos, Mneg, SignedMatching.weight, SignedMatching.totalSum, uPoly, Tri.toInt]

private theorem signedMatching_last_not_in_edges {m : ℕ} (M : SignedMatching (m + 2)) :
    (⟨m + 1, by omega⟩ : Fin (m + 2)) ∉ M.edges := by
  intro h
  have hlt := M.edges_lt ⟨m + 1, by omega⟩ h
  dsimp only at hlt
  omega

private theorem isCovered_last_iff {m : ℕ} (M : SignedMatching (m + 2)) :
    isCovered M.edges ⟨m + 1, by omega⟩ ↔ (⟨m, by omega⟩ : Fin (m + 2)) ∈ M.edges := by
  unfold isCovered
  constructor
  · rintro (h | ⟨i, hi, heq⟩)
    · exact absurd h (signedMatching_last_not_in_edges M)
    · have hi_eq : i = ⟨m, by omega⟩ := Fin.ext (by dsimp only at heq ⊢; omega)
      exact hi_eq ▸ hi
  · intro h
    exact Or.inr ⟨⟨m, by omega⟩, h, rfl⟩

/-- Restrict a `SignedMatching (m + 2)` whose last vertex `m + 1` is uncovered to `SignedMatching (m + 1)`. -/
private def restrictUncov {m : ℕ} (M : SignedMatching (m + 2))
    (hnot : (⟨m, by omega⟩ : Fin (m + 2)) ∉ M.edges) : SignedMatching (m + 1) where
  edges := M.edges.preimage (Fin.castSucc : Fin (m + 1) → Fin (m + 2))
    (fun _ _ _ _ h => Fin.castSucc_injective _ h)
  edges_lt := by
    intro i hi
    have hi' : i.castSucc ∈ M.edges := Finset.mem_preimage.mp hi
    have hne : i.val ≠ m := by
      intro heq
      have hfin : i.castSucc = ⟨m, by omega⟩ := Fin.ext (by simpa using heq)
      exact hnot (hfin ▸ hi')
    have := i.isLt
    omega
  edges_disjoint := by
    intro i hi j hj
    exact M.edges_disjoint i.castSucc (Finset.mem_preimage.mp hi) j.castSucc (Finset.mem_preimage.mp hj)
  val := fun j => M.val j.castSucc
  val_covered := by
    intro j hj
    apply M.val_covered j.castSucc
    rcases hj with hj | ⟨i, hi, heq⟩
    · exact Or.inl (Finset.mem_preimage.mp hj)
    · exact Or.inr ⟨i.castSucc, Finset.mem_preimage.mp hi, heq⟩
  val_even_uncovered := by
    intro j hj hev
    apply M.val_even_uncovered j.castSucc _ hev
    intro hcov
    apply hj
    rcases hcov with hmem | ⟨i, hi, heq⟩
    · exact Or.inl (Finset.mem_preimage.mpr hmem)
    · have hilt : i.val < m + 1 := by omega
      exact Or.inr ⟨⟨i.val, hilt⟩, Finset.mem_preimage.mpr hi, heq⟩

/-- Extend a `SignedMatching (m + 1)` by an uncovered last vertex with valid step `t`. -/
private def extendUncov {m : ℕ} (M' : SignedMatching (m + 1)) (t : Tri)
    (ht : (m + 1) % 2 = 0 → t ≠ .zero) : SignedMatching (m + 2) where
  edges := M'.edges.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  edges_lt := by
    intro i hi
    rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
    have := M'.edges_lt a ha
    change a.val + 1 < m + 2
    omega
  edges_disjoint := by
    intro i hi j hj
    rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hj with ⟨b, hb, rfl⟩
    exact M'.edges_disjoint a ha b hb
  val := fun j => if h : j.val < m + 1 then M'.val ⟨j.val, h⟩ else t
  val_covered := by
    intro j hj
    have hjlt : j.val < m + 1 := by
      rcases hj with hj | ⟨i, hi, heq⟩
      · rcases Finset.mem_map.mp hj with ⟨a, _, rfl⟩
        exact a.isLt
      · rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
        have := M'.edges_lt a ha
        change a.val + 1 = j.val at heq
        omega
    simp only [hjlt, ↓reduceDIte]
    apply M'.val_covered ⟨j.val, hjlt⟩
    rcases hj with hj | ⟨i, hi, heq⟩
    · rcases Finset.mem_map.mp hj with ⟨a, ha, hEq⟩
      have haeq : a = ⟨j.val, hjlt⟩ := Fin.ext (by simpa using congrArg Fin.val hEq)
      exact Or.inl (haeq ▸ ha)
    · rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
      exact Or.inr ⟨a, ha, heq⟩
  val_even_uncovered := by
    intro j hj hev
    by_cases hjlt : j.val < m + 1
    · simp only [hjlt, ↓reduceDIte]
      apply M'.val_even_uncovered ⟨j.val, hjlt⟩ _ hev
      intro hcov
      apply hj
      rcases hcov with hmem | ⟨a, ha, heq⟩
      · refine Or.inl (Finset.mem_map.mpr ⟨⟨j.val, hjlt⟩, hmem, ?_⟩)
        ext; rfl
      · exact Or.inr ⟨a.castSucc, Finset.mem_map.mpr ⟨a, ha, rfl⟩, heq⟩
    · simp only [hjlt, ↓reduceDIte]
      have hjeq : j.val = m + 1 := by omega
      exact ht (hjeq ▸ hev)

/-- Restrict a `SignedMatching (m + 2)` that contains edge `{m, m + 1}` to `SignedMatching m`. -/
private def restrictCov {m : ℕ} (M : SignedMatching (m + 2))
    (hmem : (⟨m, by omega⟩ : Fin (m + 2)) ∈ M.edges) : SignedMatching m where
  edges := M.edges.preimage (fun i : Fin m => ⟨i.val, by omega⟩)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
  edges_lt := by
    intro i hi
    have hi' : (⟨i.val, by omega⟩ : Fin (m + 2)) ∈ M.edges := Finset.mem_preimage.mp hi
    have hdisj := M.edges_disjoint ⟨i.val, by omega⟩ hi' ⟨m, by omega⟩ hmem
    dsimp only at hdisj
    have := i.isLt
    omega
  edges_disjoint := by
    intro i hi j hj
    exact M.edges_disjoint ⟨i.val, by omega⟩ (Finset.mem_preimage.mp hi)
      ⟨j.val, by omega⟩ (Finset.mem_preimage.mp hj)
  val := fun j => M.val ⟨j.val, by omega⟩
  val_covered := by
    intro j hj
    apply M.val_covered ⟨j.val, by omega⟩
    rcases hj with hj | ⟨i, hi, heq⟩
    · exact Or.inl (Finset.mem_preimage.mp hj)
    · exact Or.inr ⟨⟨i.val, by omega⟩, Finset.mem_preimage.mp hi, heq⟩
  val_even_uncovered := by
    intro j hj hev
    apply M.val_even_uncovered ⟨j.val, by omega⟩ _ hev
    intro hcov
    apply hj
    rcases hcov with hcov | ⟨i, hi, heq⟩
    · exact Or.inl (Finset.mem_preimage.mpr hcov)
    · have hilt : i.val < m := by have := j.isLt; dsimp only at heq; omega
      exact Or.inr ⟨⟨i.val, hilt⟩, Finset.mem_preimage.mpr hi, heq⟩

private def embAdd2 (m : ℕ) : Fin m ↪ Fin (m + 2) :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩

private theorem embAdd2_val {m : ℕ} (i : Fin m) : (embAdd2 m i).val = i.val := rfl

/-- Extend a `SignedMatching m` by adding edge `{m, m + 1}`. -/
private def extendCov {m : ℕ} (M'' : SignedMatching m) : SignedMatching (m + 2) where
  edges := insert ⟨m, by omega⟩ (M''.edges.map (embAdd2 m))
  edges_lt := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · dsimp only; omega
    · rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
      have := M''.edges_lt a ha
      rw [embAdd2_val]; omega
  edges_disjoint := by
    intro i hi j hj
    rcases Finset.mem_insert.mp hi with rfl | hi <;>
    rcases Finset.mem_insert.mp hj with rfl | hj
    · dsimp only; omega
    · rcases Finset.mem_map.mp hj with ⟨b, _, rfl⟩
      rw [embAdd2_val]; dsimp only; omega
    · rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
      have := M''.edges_lt a ha
      rw [embAdd2_val]; dsimp only; omega
    · rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hj with ⟨b, hb, rfl⟩
      rw [embAdd2_val, embAdd2_val]
      exact M''.edges_disjoint a ha b hb
  val := fun j => if h : j.val < m then M''.val ⟨j.val, h⟩ else .zero
  val_covered := by
    intro j hj
    by_cases hjlt : j.val < m
    · simp only [hjlt, ↓reduceDIte]
      apply M''.val_covered ⟨j.val, hjlt⟩
      rcases hj with hj | ⟨i, hi, heq⟩
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · dsimp only at hjlt; omega
        · rcases Finset.mem_map.mp hj with ⟨a, ha, hEq⟩
          have haeq : a = ⟨j.val, hjlt⟩ :=
            Fin.ext (by simpa [embAdd2_val] using congrArg Fin.val hEq)
          exact Or.inl (haeq ▸ ha)
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · dsimp only at heq; omega
        · rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
          rw [embAdd2_val] at heq
          exact Or.inr ⟨a, ha, heq⟩
    · simp only [hjlt, ↓reduceDIte]
  val_even_uncovered := by
    intro j hj hev
    have hjlt : j.val < m := by
      by_contra hge
      apply hj
      by_cases hjm : j.val = m
      · exact Or.inl (by convert Finset.mem_insert_self _ _ using 1; exact Fin.ext hjm)
      · have hjeq : j.val = m + 1 := by have := j.isLt; omega
        exact Or.inr ⟨⟨m, by omega⟩, Finset.mem_insert_self _ _, by dsimp only; omega⟩
    simp only [hjlt, ↓reduceDIte]
    apply M''.val_even_uncovered ⟨j.val, hjlt⟩ _ hev
    intro hcov
    apply hj
    rcases hcov with hcov | ⟨a, ha, heq⟩
    · exact Or.inl (Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨⟨j.val, hjlt⟩, hcov, Fin.ext rfl⟩))
    · exact Or.inr ⟨embAdd2 m a,
        Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, ha, rfl⟩), heq⟩

/-- **Signed-Matching Recurrence (Phase 4 Theorem 3 Step 1)**:
`E (m + 2) = stepWeight (m + 1) * E (m + 1) - E m` for every `m : ℕ`. -/
theorem E_succ_succ (m : ℕ) : E (m + 2) = stepWeight (m + 1) * E (m + 1) - E m := by
  unfold E
  let A := (Finset.univ : Finset (SignedMatching (m + 2))).filter
    (fun M => (⟨m, by omega⟩ : Fin (m + 2)) ∉ M.edges)
  let B := (Finset.univ : Finset (SignedMatching (m + 2))).filter
    (fun M => (⟨m, by omega⟩ : Fin (m + 2)) ∈ M.edges)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro M hA hB
    exact (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2
  have hunion : (Finset.univ : Finset (SignedMatching (m + 2))) = A ∪ B := by
    ext M; simp only [A, B, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    tauto
  rw [hunion, Finset.sum_union hdisj, sub_eq_add_neg]
  congr 1
  · -- Uncovered last vertex: bijection `A ≃ validSteps × SignedMatching (m + 1)`
    let validSteps : Finset Tri :=
      if (m + 1) % 2 = 0 then {.pos, .neg} else {.pos, .zero, .neg}
    have hsw : stepWeight (m + 1) = ∑ t ∈ validSteps, qPow t.toInt := by
      unfold stepWeight validSteps
      split_ifs
      · rw [Finset.sum_pair (by decide)]; simp [uPoly, Tri.toInt]
      · rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        simp [uPoly, Tri.toInt, qPow_zero]; ring
    rw [hsw, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij
      (fun M hM => (M.val ⟨m + 1, by omega⟩, restrictUncov M (Finset.mem_filter.mp hM).2))
      ?_ ?_ ?_ ?_
    · intro M hM
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      have hnot := (Finset.mem_filter.mp hM).2
      have huncov : ¬ isCovered M.edges ⟨m + 1, by omega⟩ := by
        rwa [isCovered_last_iff]
      dsimp only [validSteps]
      split_ifs with hev
      · have hnz := M.val_even_uncovered ⟨m + 1, by omega⟩ huncov hev
        cases ht : M.val ⟨m + 1, by omega⟩ <;> simp_all
      · cases M.val ⟨m + 1, by omega⟩ <;> simp
    · intro M₁ hM₁ M₂ hM₂ hEq
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨hval, hres⟩
      have hnot₁ := (Finset.mem_filter.mp hM₁).2
      have hnot₂ := (Finset.mem_filter.mp hM₂).2
      ext j
      · by_cases hj : j.val < m + 1
        · have he := congrArg (fun N : SignedMatching (m + 1) => (⟨j.val, hj⟩ : Fin (m + 1)) ∈ N.edges) hres
          have h1 : (⟨j.val, hj⟩ : Fin (m + 1)) ∈ (restrictUncov M₁ hnot₁).edges ↔ j ∈ M₁.edges := by
            simpa [restrictUncov] using (Finset.mem_preimage (s := M₁.edges)
              (f := (Fin.castSucc : Fin (m + 1) → Fin (m + 2)))
              (hf := fun _ _ _ _ h => Fin.castSucc_injective _ h) (x := ⟨j.val, hj⟩))
          have h2 : (⟨j.val, hj⟩ : Fin (m + 1)) ∈ (restrictUncov M₂ hnot₂).edges ↔ j ∈ M₂.edges := by
            simpa [restrictUncov] using (Finset.mem_preimage (s := M₂.edges)
              (f := (Fin.castSucc : Fin (m + 1) → Fin (m + 2)))
              (hf := fun _ _ _ _ h => Fin.castSucc_injective _ h) (x := ⟨j.val, hj⟩))
          exact h1.symm.trans ((eq_iff_iff.mp he).trans h2)
        · have hjeq : j = ⟨m + 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp only; omega)
          rw [hjeq]
          exact iff_of_false (signedMatching_last_not_in_edges M₁) (signedMatching_last_not_in_edges M₂)
      · by_cases hj : j.val < m + 1
        · exact congrArg (fun N : SignedMatching (m + 1) => N.val ⟨j.val, hj⟩) hres
        · have hjeq : j = ⟨m + 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp only; omega)
          rw [hjeq, hval]
    · rintro ⟨t, M'⟩ hmem
      rw [Finset.mem_product] at hmem
      have ht : (m + 1) % 2 = 0 → t ≠ .zero := by
        intro hev
        have hm := hmem.1
        simp only [validSteps, hev, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> decide
      refine ⟨extendUncov M' t ht, ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, extendUncov, Finset.mem_map]
        rintro ⟨a, ha, hEq⟩
        have := M'.edges_lt a ha
        have hv : a.val = m := by simpa using congrArg Fin.val hEq
        omega
      · refine Prod.ext (by simp [extendUncov]) ?_
        ext j
        · simp [restrictUncov, extendUncov]
        · simp [restrictUncov, extendUncov]; omega
    · intro M hM
      have hnot := (Finset.mem_filter.mp hM).2
      have hcard : M.edges.card = (restrictUncov M hnot).edges.card := by
        symm
        refine Finset.card_bij (fun i _ => i.castSucc) ?_ ?_ ?_
        · intro i hi; simp only [restrictUncov] at hi; exact Finset.mem_preimage.mp hi
        · intro a _ b _ h; exact Fin.castSucc_injective _ h
        · intro j hj
          have hjlt : j.val < m + 1 := by
            have := M.edges_lt j hj; omega
          exact ⟨⟨j.val, hjlt⟩, by simp only [restrictUncov]; exact Finset.mem_preimage.mpr hj, Fin.ext rfl⟩
      have hsum : M.totalSum = (M.val ⟨m + 1, by omega⟩).toInt + (restrictUncov M hnot).totalSum := by
        unfold SignedMatching.totalSum
        rw [Fin.sum_univ_castSucc]
        change (∑ x : Fin (m + 1), (M.val x.castSucc).toInt) + (M.val ⟨m + 1, by omega⟩).toInt = _
        rw [add_comm]
        rfl
      dsimp only [SignedMatching.weight]
      rw [hcard, hsum, qPow_add]
      ring
  · -- Covered last vertex: bijection `B ≃ SignedMatching m` flipping sign
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun M hM => restrictCov M (Finset.mem_filter.mp hM).2)
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_ ?_
    · intro M₁ hM₁ M₂ hM₂ hEq
      have hmem₁ := (Finset.mem_filter.mp hM₁).2
      have hmem₂ := (Finset.mem_filter.mp hM₂).2
      ext j
      · by_cases hj : j.val < m
        · have he := congrArg (fun N : SignedMatching m => (⟨j.val, hj⟩ : Fin m) ∈ N.edges) hEq
          have h1 : (⟨j.val, hj⟩ : Fin m) ∈ (restrictCov M₁ hmem₁).edges ↔ j ∈ M₁.edges := by
            simpa [restrictCov] using (Finset.mem_preimage (s := M₁.edges)
              (f := fun i : Fin m => (⟨i.val, by omega⟩ : Fin (m + 2)))
              (hf := fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h)) (x := ⟨j.val, hj⟩))
          have h2 : (⟨j.val, hj⟩ : Fin m) ∈ (restrictCov M₂ hmem₂).edges ↔ j ∈ M₂.edges := by
            simpa [restrictCov] using (Finset.mem_preimage (s := M₂.edges)
              (f := fun i : Fin m => (⟨i.val, by omega⟩ : Fin (m + 2)))
              (hf := fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h)) (x := ⟨j.val, hj⟩))
          exact h1.symm.trans ((eq_iff_iff.mp he).trans h2)
        · by_cases hjm : j.val = m
          · have hjeq : j = ⟨m, by omega⟩ := Fin.ext hjm
            rw [hjeq]; exact iff_of_true hmem₁ hmem₂
          · have hjeq : j = ⟨m + 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp only; omega)
            rw [hjeq]
            exact iff_of_false (signedMatching_last_not_in_edges M₁) (signedMatching_last_not_in_edges M₂)
      · by_cases hj : j.val < m
        · exact congrArg (fun N : SignedMatching m => N.val ⟨j.val, hj⟩) hEq
        · have hcov₁ : isCovered M₁.edges j := by
            by_cases hjm : j.val = m
            · exact Or.inl (by convert hmem₁ using 1; ext; exact hjm)
            · exact Or.inr ⟨⟨m, by omega⟩, hmem₁, by have := j.isLt; dsimp only; omega⟩
          have hcov₂ : isCovered M₂.edges j := by
            by_cases hjm : j.val = m
            · exact Or.inl (by convert hmem₂ using 1; ext; exact hjm)
            · exact Or.inr ⟨⟨m, by omega⟩, hmem₂, by have := j.isLt; dsimp only; omega⟩
          rw [M₁.val_covered j hcov₁, M₂.val_covered j hcov₂]
    · intro M'' _
      refine ⟨extendCov M'', ?_, ?_⟩
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, extendCov]
        exact Finset.mem_insert_self _ _
      · ext j
        · simp only [restrictCov, extendCov, Finset.mem_preimage, Finset.mem_insert,
            Finset.mem_map]
          constructor
          · rintro (h | ⟨a, ha, hEq⟩)
            · have : j.val = m := by simpa using congrArg Fin.val h
              have := j.isLt; omega
            · have haeq : a = j := Fin.ext (by simpa [embAdd2_val] using congrArg Fin.val hEq)
              exact haeq ▸ ha
          · intro hj; exact Or.inr ⟨j, hj, Fin.ext rfl⟩
        · simp [restrictCov, extendCov]
    · intro M hM
      have hmem := (Finset.mem_filter.mp hM).2
      have hcard : M.edges.card = (restrictCov M hmem).edges.card + 1 := by
        have h1 : M.edges.card = (M.edges.erase ⟨m, by omega⟩).card + 1 := by
          rw [Finset.card_erase_add_one hmem]
        rw [h1]
        congr 1
        refine Finset.card_bij (fun j hj => ⟨j.val, by
          have hjmem := (Finset.mem_erase.mp hj).2
          have hjne := (Finset.mem_erase.mp hj).1
          have := M.edges_lt j hjmem
          have hneval : j.val ≠ m := fun h => hjne (Fin.ext h)
          omega⟩) ?_ ?_ ?_
        · intro j hj
          simp only [restrictCov]
          exact Finset.mem_preimage.mpr (Finset.mem_erase.mp hj).2
        · intro a _ b _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i hi
          simp only [restrictCov] at hi
          refine ⟨⟨i.val, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_preimage.mp hi⟩, rfl⟩
          intro h; have hval : i.val = m := by simpa using congrArg Fin.val h
          have := i.isLt; omega
      have hsum : M.totalSum = (restrictCov M hmem).totalSum := by
        unfold SignedMatching.totalSum
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hm0 : M.val ⟨m, by omega⟩ = .zero := M.val_covered _ (Or.inl hmem)
        have hm1 : M.val ⟨m + 1, by omega⟩ = .zero :=
          M.val_covered _ (Or.inr ⟨⟨m, by omega⟩, hmem, rfl⟩)
        have hidx1 : (Fin.last (m + 1) : Fin (m + 2)) = ⟨m + 1, by omega⟩ := Fin.ext rfl
        have hidx0 : (Fin.last m).castSucc = (⟨m, by omega⟩ : Fin (m + 2)) := Fin.ext rfl
        rw [hidx1, hidx0, hm1, hm0]
        simp only [show Tri.zero.toInt = 0 from rfl, add_zero, restrictCov]
        exact Finset.sum_congr rfl fun j _ => congrArg (fun x => (M.val x).toInt) (Fin.ext rfl)
      dsimp only [SignedMatching.weight]
      rw [hcard, hsum, pow_succ]
      ring

theorem E_odd_recurrence (n : ℕ) : E (2 * n + 5) = cPoly * E (2 * n + 3) - E (2 * n + 1) := by
  have h1 := E_succ_succ (2 * n + 3)
  have h2 := E_succ_succ (2 * n + 2)
  have h3 := E_succ_succ (2 * n + 1)
  have hw4 : stepWeight (2 * n + 4) = uPoly := by
    unfold stepWeight; simp [show (2 * n + 4) % 2 = 0 by omega]
  have hw3 : stepWeight (2 * n + 3) = uPoly + 1 := by
    unfold stepWeight; simp
  have hw2 : stepWeight (2 * n + 2) = uPoly := by
    unfold stepWeight; simp [show (2 * n + 2) % 2 = 0 by omega]
  rw [hw4] at h1
  rw [hw3] at h2
  rw [hw2] at h3
  have h3' : uPoly * E (2 * n + 2) = E (2 * n + 3) + E (2 * n + 1) := by
    calc
      uPoly * E (2 * n + 2) = (uPoly * E (2 * n + 2) - E (2 * n + 1)) + E (2 * n + 1) := by ring
      _ = E (2 * n + 3) + E (2 * n + 1) := by rw [← h3]
  rw [h1, h2, cPoly_eq_uPoly]
  calc
    uPoly * ((uPoly + 1) * E (2 * n + 3) - E (2 * n + 2)) - E (2 * n + 3)
      = uPoly * (uPoly + 1) * E (2 * n + 3) - uPoly * E (2 * n + 2) - E (2 * n + 3) := by ring
    _ = uPoly * (uPoly + 1) * E (2 * n + 3) - (E (2 * n + 3) + E (2 * n + 1)) - E (2 * n + 3) := by
        rw [h3']
    _ = (uPoly * (uPoly + 1) - 2) * E (2 * n + 3) - E (2 * n + 1) := by ring

/-- For every `n : ℕ`, `E (2 * n + 1) = D (n + 1)`. -/
theorem E_odd_eq_D (n : ℕ) : E (2 * n + 1) = D (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [E_one, D_one]
    | 1 =>
      have h2 := E_succ_succ 0
      have h3 := E_succ_succ 1
      have hw1 : stepWeight 1 = uPoly + 1 := by unfold stepWeight; simp
      have hw2 : stepWeight 2 = uPoly := by unfold stepWeight; simp
      rw [hw1, E_one, E_zero] at h2
      rw [hw2, h2, E_one] at h3
      rw [show 2 * 1 + 1 = 3 by rfl, h3, D_two, cPoly_eq_uPoly]
      ring
    | k + 2 =>
      rw [show 2 * (k + 2) + 1 = 2 * k + 5 by omega, E_odd_recurrence k,
        show 2 * k + 3 = 2 * (k + 1) + 1 by omega, ih (k + 1) (by omega), ih k (by omega),
        show k + 2 + 1 = (k + 1) + 2 by omega, D_recurrence (k := k + 1) (by omega)]

end

/-! ### Step 2: Least-Trigger Sign-Reversing Involution on `SignedMatching m` -/

/-- Position `i` (`i + 1 < m`) is a **trigger** of `M : SignedMatching m` when either
`{i, i + 1}` is an edge of `M`, or both `i, i + 1` are uncovered and form a forbidden peak/valley. -/
def SignedMatching.IsTrigger {m : ℕ} (M : SignedMatching m) (i : ℕ) : Prop :=
  ∃ hi : i + 1 < m,
    (⟨i, by omega⟩ : Fin m) ∈ M.edges ∨
    (¬ isCovered M.edges ⟨i, by omega⟩ ∧ ¬ isCovered M.edges ⟨i + 1, hi⟩ ∧
      ((M.val ⟨i, by omega⟩ = .pos ∧ M.val ⟨i + 1, hi⟩ = .neg ∧ 0 ≤ M.prefixSum i) ∨
       (M.val ⟨i, by omega⟩ = .neg ∧ M.val ⟨i + 1, hi⟩ = .pos ∧ M.prefixSum i ≤ -1)))

instance instDecidableIsTrigger {m : ℕ} (M : SignedMatching m) (i : ℕ) :
    Decidable (M.IsTrigger i) := by
  by_cases hi : i + 1 < m
  · have hiff : M.IsTrigger i ↔
        (⟨i, by omega⟩ : Fin m) ∈ M.edges ∨
        (¬ isCovered M.edges ⟨i, by omega⟩ ∧ ¬ isCovered M.edges ⟨i + 1, hi⟩ ∧
          ((M.val ⟨i, by omega⟩ = .pos ∧ M.val ⟨i + 1, hi⟩ = .neg ∧ 0 ≤ M.prefixSum i) ∨
           (M.val ⟨i, by omega⟩ = .neg ∧ M.val ⟨i + 1, hi⟩ = .pos ∧ M.prefixSum i ≤ -1))) :=
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩
    exact decidable_of_iff' _ hiff
  · exact isFalse (fun ⟨h, _⟩ => hi h)

/-- Set of trigger indices of `M`. -/
def SignedMatching.triggers {m : ℕ} (M : SignedMatching m) : Finset ℕ :=
  (Finset.range m).filter M.IsTrigger

/-- Switch `M` at a trigger position `i`: remove edge `{i, i + 1}` and insert the forbidden
pair `(+1, -1)` / `(-1, +1)` matching the sign of `prefixSum i`, or vice versa. -/
def SignedMatching.switchAt {m : ℕ} (M : SignedMatching m) (i : ℕ) (htrig : M.IsTrigger i) :
    SignedMatching m :=
  have hi : i + 1 < m := htrig.1
  if hedge : (⟨i, by omega⟩ : Fin m) ∈ M.edges then
    { edges := M.edges.erase ⟨i, by omega⟩
      edges_lt := fun j hj => M.edges_lt j (Finset.mem_erase.mp hj).2
      edges_disjoint := fun a ha b hb =>
        M.edges_disjoint a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2
      val := fun j =>
        if j.val = i then (if 0 ≤ M.prefixSum i then .pos else .neg)
        else if j.val = i + 1 then (if 0 ≤ M.prefixSum i then .neg else .pos)
        else M.val j
      val_covered := by
        intro j hj
        have hji : j.val ≠ i := by
          intro heq
          rcases hj with hmem | ⟨a, ha, haeq⟩
          · exact (Finset.mem_erase.mp hmem).1 (Fin.ext heq)
          · exact M.edges_disjoint a (Finset.mem_erase.mp ha).2 ⟨i, by omega⟩ hedge (by dsimp only; omega)
        have hji1 : j.val ≠ i + 1 := by
          intro heq
          rcases hj with hmem | ⟨a, ha, haeq⟩
          · exact M.edges_disjoint ⟨i, by omega⟩ hedge j (Finset.mem_erase.mp hmem).2 (by dsimp only; omega)
          · exact (Finset.mem_erase.mp ha).1 (Fin.ext (by dsimp only; omega))
        simp only [hji, hji1, ↓reduceIte]
        apply M.val_covered j
        rcases hj with hmem | ⟨a, ha, haeq⟩
        · exact Or.inl (Finset.mem_erase.mp hmem).2
        · exact Or.inr ⟨a, (Finset.mem_erase.mp ha).2, haeq⟩
      val_even_uncovered := by
        intro j hj hev
        by_cases hji : j.val = i
        · simp only [hji, ↓reduceIte]; split_ifs <;> decide
        · by_cases hji1 : j.val = i + 1
          · simp only [hji1, Nat.add_eq_left, one_ne_zero, ↓reduceIte]; split_ifs <;> decide
          · simp only [hji, hji1, ↓reduceIte]
            apply M.val_even_uncovered j _ hev
            intro hcov
            apply hj
            rcases hcov with hmem | ⟨a, ha, haeq⟩
            · exact Or.inl (Finset.mem_erase.mpr ⟨fun h => hji (congrArg Fin.val h), hmem⟩)
            · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨fun h => hji1 (by
                have hval : a.val = i := by simpa using congrArg Fin.val h
                omega), ha⟩, haeq⟩ }
  else
    have hunc : ¬ isCovered M.edges ⟨i, by omega⟩ ∧ ¬ isCovered M.edges ⟨i + 1, hi⟩ := by
      rcases htrig.2 with h | ⟨h1, h2, _⟩
      · exact absurd h hedge
      · exact ⟨h1, h2⟩
    { edges := insert ⟨i, by omega⟩ M.edges
      edges_lt := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact M.edges_lt j hj
      edges_disjoint := by
        intro a ha b hb
        rcases Finset.mem_insert.mp ha with rfl | ha <;>
        rcases Finset.mem_insert.mp hb with rfl | hb
        · dsimp only; omega
        · intro heq
          apply hunc.2
          exact Or.inl (by convert hb using 1; ext; exact heq)
        · intro heq
          apply hunc.1
          exact Or.inr ⟨a, ha, heq⟩
        · exact M.edges_disjoint a ha b hb
      val := fun j =>
        if j.val = i ∨ j.val = i + 1 then .zero else M.val j
      val_covered := by
        intro j hj
        by_cases hji : j.val = i ∨ j.val = i + 1
        · simp only [hji, ↓reduceIte]
        · simp only [hji, ↓reduceIte]
          apply M.val_covered j
          rcases hj with hmem | ⟨a, ha, haeq⟩
          · rcases Finset.mem_insert.mp hmem with rfl | hmem
            · exfalso; exact hji (Or.inl rfl)
            · exact Or.inl hmem
          · rcases Finset.mem_insert.mp ha with rfl | ha
            · exfalso; exact hji (Or.inr haeq.symm)
            · exact Or.inr ⟨a, ha, haeq⟩
      val_even_uncovered := by
        intro j hj hev
        have hji : ¬ (j.val = i ∨ j.val = i + 1) := by
          rintro (h1 | h2)
          · exact hj (Or.inl (by convert Finset.mem_insert_self _ _ using 1; ext; exact h1))
          · exact hj (Or.inr ⟨⟨i, by omega⟩, Finset.mem_insert_self _ _, h2.symm⟩)
        simp only [hji, ↓reduceIte]
        apply M.val_even_uncovered j _ hev
        intro hcov
        apply hj
        rcases hcov with hmem | ⟨a, ha, haeq⟩
        · exact Or.inl (Finset.mem_insert_of_mem hmem)
        · exact Or.inr ⟨a, Finset.mem_insert_of_mem ha, haeq⟩ }

private theorem switchAt_edges_of_mem {m : ℕ} (M : SignedMatching m) (i : ℕ) (htrig : M.IsTrigger i)
    (hedge : (⟨i, by have := htrig.1; omega⟩ : Fin m) ∈ M.edges) :
    (M.switchAt i htrig).edges = M.edges.erase ⟨i, by have := htrig.1; omega⟩ := by
  unfold SignedMatching.switchAt; simp only [hedge, ↓reduceDIte]

private theorem switchAt_edges_of_notMem {m : ℕ} (M : SignedMatching m) (i : ℕ) (htrig : M.IsTrigger i)
    (hedge : (⟨i, by have := htrig.1; omega⟩ : Fin m) ∉ M.edges) :
    (M.switchAt i htrig).edges = insert ⟨i, by have := htrig.1; omega⟩ M.edges := by
  unfold SignedMatching.switchAt; simp only [hedge, ↓reduceDIte]

private theorem switchAt_val_of_mem {m : ℕ} (M : SignedMatching m) (i : ℕ) (htrig : M.IsTrigger i)
    (hedge : (⟨i, by have := htrig.1; omega⟩ : Fin m) ∈ M.edges) (j : Fin m) :
    (M.switchAt i htrig).val j =
      if j.val = i then (if 0 ≤ M.prefixSum i then .pos else .neg)
      else if j.val = i + 1 then (if 0 ≤ M.prefixSum i then .neg else .pos)
      else M.val j := by
  unfold SignedMatching.switchAt; simp only [hedge, ↓reduceDIte]

private theorem switchAt_val_of_notMem {m : ℕ} (M : SignedMatching m) (i : ℕ) (htrig : M.IsTrigger i)
    (hedge : (⟨i, by have := htrig.1; omega⟩ : Fin m) ∉ M.edges) (j : Fin m) :
    (M.switchAt i htrig).val j =
      if j.val = i ∨ j.val = i + 1 then .zero else M.val j := by
  unfold SignedMatching.switchAt; simp only [hedge, ↓reduceDIte]

private theorem switchAt_val_of_ne {m : ℕ} (M : SignedMatching m) (i : ℕ) (htrig : M.IsTrigger i)
    {j : Fin m} (hj1 : j.val ≠ i) (hj2 : j.val ≠ i + 1) :
    (M.switchAt i htrig).val j = M.val j := by
  have hi : i + 1 < m := htrig.1
  by_cases hedge : (⟨i, by omega⟩ : Fin m) ∈ M.edges
  · rw [switchAt_val_of_mem M i htrig hedge j]; simp [hj1, hj2]
  · rw [switchAt_val_of_notMem M i htrig hedge j]; simp [hj1, hj2]

private theorem switchAt_edges_mem_of_ne {m : ℕ} (M : SignedMatching m) (i : ℕ) (htrig : M.IsTrigger i)
    {j : Fin m} (hj : j.val ≠ i) :
    j ∈ (M.switchAt i htrig).edges ↔ j ∈ M.edges := by
  have hi : i + 1 < m := htrig.1
  have hjne : j ≠ ⟨i, by omega⟩ := fun h => hj (congrArg Fin.val h)
  by_cases hedge : (⟨i, by omega⟩ : Fin m) ∈ M.edges
  · rw [switchAt_edges_of_mem M i htrig hedge]; simp [Finset.mem_erase, hjne]
  · rw [switchAt_edges_of_notMem M i htrig hedge]; simp [Finset.mem_insert, hjne]

private theorem switchAt_isCovered_of_ne {m : ℕ} (M : SignedMatching m) (i : ℕ) (htrig : M.IsTrigger i)
    {j : Fin m} (hj1 : j.val ≠ i) (hj2 : j.val ≠ i + 1) :
    isCovered (M.switchAt i htrig).edges j ↔ isCovered M.edges j := by
  unfold isCovered
  constructor
  · rintro (h | ⟨a, ha, haeq⟩)
    · exact Or.inl ((switchAt_edges_mem_of_ne M i htrig hj1).mp h)
    · have ha_ne : a.val ≠ i := by omega
      exact Or.inr ⟨a, (switchAt_edges_mem_of_ne M i htrig ha_ne).mp ha, haeq⟩
  · rintro (h | ⟨a, ha, haeq⟩)
    · exact Or.inl ((switchAt_edges_mem_of_ne M i htrig hj1).mpr h)
    · have ha_ne : a.val ≠ i := by omega
      exact Or.inr ⟨a, (switchAt_edges_mem_of_ne M i htrig ha_ne).mpr ha, haeq⟩

private theorem switchAt_prefixSum_of_le {m : ℕ} (M : SignedMatching m) (i : ℕ) (htrig : M.IsTrigger i)
    {r : ℕ} (hr : r ≤ i) :
    (M.switchAt i htrig).prefixSum r = M.prefixSum r := by
  unfold SignedMatching.prefixSum
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjlt : j.val < r := (Finset.mem_filter.mp hj).2
  rw [switchAt_val_of_ne M i htrig (by omega) (by omega)]

private theorem switchAt_pair_sum_eq {m : ℕ} (M : SignedMatching m) (i : ℕ) (htrig : M.IsTrigger i) :
    ((M.switchAt i htrig).val ⟨i, by have := htrig.1; omega⟩).toInt +
      ((M.switchAt i htrig).val ⟨i + 1, htrig.1⟩).toInt =
    (M.val ⟨i, by have := htrig.1; omega⟩).toInt + (M.val ⟨i + 1, htrig.1⟩).toInt := by
  have hi : i + 1 < m := htrig.1
  by_cases hedge : (⟨i, by omega⟩ : Fin m) ∈ M.edges
  · rw [switchAt_val_of_mem M i htrig hedge, switchAt_val_of_mem M i htrig hedge]
    have h1 : M.val ⟨i, by omega⟩ = .zero := M.val_covered _ (Or.inl hedge)
    have h2 : M.val ⟨i + 1, hi⟩ = .zero := M.val_covered _ (Or.inr ⟨⟨i, by omega⟩, hedge, rfl⟩)
    rw [h1, h2]
    dsimp only
    split_ifs <;> first | omega | simp [Tri.toInt]
  · rw [switchAt_val_of_notMem M i htrig hedge, switchAt_val_of_notMem M i htrig hedge]
    rcases htrig.2 with h | ⟨_, _, ⟨hp, hn, _⟩ | ⟨hn, hp, _⟩⟩
    · exact absurd h hedge
    · simp [hp, hn, Tri.toInt]
    · simp [hn, hp, Tri.toInt]

private theorem switchAt_totalSum {m : ℕ} (M : SignedMatching m) (i : ℕ) (htrig : M.IsTrigger i) :
    (M.switchAt i htrig).totalSum = M.totalSum := by
  have hi : i + 1 < m := htrig.1
  let p0 : Fin m := ⟨i, by omega⟩
  let p1 : Fin m := ⟨i + 1, hi⟩
  have hne : p0 ≠ p1 := fun h => by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
  unfold SignedMatching.totalSum
  have hsplit : ∀ f : Fin m → ℤ,
      (∑ j : Fin m, f j) = f p0 + f p1 + ∑ j ∈ (Finset.univ.erase p1).erase p0, f j := by
    intro f
    have hp0 : p0 ∈ Finset.univ.erase p1 := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have h1 := Finset.add_sum_erase (Finset.univ.erase p1) f hp0
    have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) f (Finset.mem_univ p1)
    linarith
  rw [hsplit, hsplit]
  have hrest : ∑ j ∈ (Finset.univ.erase p1).erase p0, ((M.switchAt i htrig).val j).toInt =
      ∑ j ∈ (Finset.univ.erase p1).erase p0, (M.val j).toInt := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : j ≠ p0 := (Finset.mem_erase.mp hj).1
    have hj1 : j ≠ p1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    rw [switchAt_val_of_ne M i htrig
      (fun h => hj0 (Fin.ext h)) (fun h => hj1 (Fin.ext h))]
  rw [hrest, switchAt_pair_sum_eq M i htrig]

private theorem switchAt_weight {m : ℕ} (M : SignedMatching m) (i : ℕ) (htrig : M.IsTrigger i) :
    (M.switchAt i htrig).weight = - M.weight := by
  have hi : i + 1 < m := htrig.1
  unfold SignedMatching.weight
  rw [switchAt_totalSum M i htrig]
  have hcard : (-1 : LPoly) ^ (M.switchAt i htrig).edges.card = - ((-1 : LPoly) ^ M.edges.card) := by
    by_cases hedge : (⟨i, by omega⟩ : Fin m) ∈ M.edges
    · rw [switchAt_edges_of_mem M i htrig hedge]
      have h1 : M.edges.card = (M.edges.erase ⟨i, by omega⟩).card + 1 :=
        (Finset.card_erase_add_one hedge).symm
      rw [h1, pow_succ]
      ring
    · rw [switchAt_edges_of_notMem M i htrig hedge, Finset.card_insert_of_notMem hedge, pow_succ]
      ring
  rw [hcard]
  ring

private theorem switchAt_isTrigger_self {m : ℕ} (M : SignedMatching m) (i : ℕ) (htrig : M.IsTrigger i) :
    (M.switchAt i htrig).IsTrigger i := by
  have hi : i + 1 < m := htrig.1
  refine ⟨hi, ?_⟩
  have hps : (M.switchAt i htrig).prefixSum i = M.prefixSum i :=
    switchAt_prefixSum_of_le M i htrig le_rfl
  by_cases hedge : (⟨i, by omega⟩ : Fin m) ∈ M.edges
  · right
    have hcov0 : ¬ isCovered (M.switchAt i htrig).edges ⟨i, by omega⟩ := by
      rw [switchAt_edges_of_mem M i htrig hedge]
      simp only [isCovered, Finset.mem_erase]
      rintro (⟨h, _⟩ | ⟨a, ⟨_, ha⟩, haeq⟩)
      · exact h rfl
      · exact M.edges_disjoint a ha ⟨i, by omega⟩ hedge haeq
    have hcov1 : ¬ isCovered (M.switchAt i htrig).edges ⟨i + 1, hi⟩ := by
      rw [switchAt_edges_of_mem M i htrig hedge]
      simp only [isCovered, Finset.mem_erase]
      rintro (⟨_, hmem⟩ | ⟨a, ⟨hne, _⟩, haeq⟩)
      · exact M.edges_disjoint ⟨i, by omega⟩ hedge ⟨i + 1, hi⟩ hmem rfl
      · exact hne (Fin.ext (by dsimp only; omega))
    refine ⟨hcov0, hcov1, ?_⟩
    rw [hps, switchAt_val_of_mem M i htrig hedge, switchAt_val_of_mem M i htrig hedge]
    by_cases h0 : 0 ≤ M.prefixSum i
    · left; simp [h0]
    · right; simp [h0]; omega
  · left
    rw [switchAt_edges_of_notMem M i htrig hedge]
    exact Finset.mem_insert_self _ _

private theorem switchAt_no_earlier_trigger {m : ℕ} (M : SignedMatching m) (i : ℕ)
    (htrig : M.IsTrigger i) (hleast : ∀ j < i, ¬ M.IsTrigger j) :
    ∀ j < i, ¬ (M.switchAt i htrig).IsTrigger j := by
  have hi : i + 1 < m := htrig.1
  intro j hji htr'
  by_cases hj1 : j + 1 < i
  · apply hleast j hji
    refine ⟨by omega, ?_⟩
    rcases htr'.2 with h | ⟨hc0, hc1, hpat⟩
    · exact Or.inl ((switchAt_edges_mem_of_ne M i htrig (by dsimp only; omega)).mp h)
    · right
      rw [switchAt_isCovered_of_ne M i htrig (by dsimp only; omega) (by dsimp only; omega)] at hc0
      rw [switchAt_isCovered_of_ne M i htrig (by dsimp only; omega) (by dsimp only; omega)] at hc1
      rw [switchAt_val_of_ne M i htrig (by dsimp only; omega) (by dsimp only; omega),
          switchAt_val_of_ne M i htrig (by dsimp only; omega) (by dsimp only; omega),
          switchAt_prefixSum_of_le M i htrig (by omega)] at hpat
      exact ⟨hc0, hc1, hpat⟩
  · -- Case `j + 1 = i`
    have hji_eq : j + 1 = i := by omega
    have hps_i : (M.switchAt i htrig).prefixSum i = M.prefixSum i :=
      switchAt_prefixSum_of_le M i htrig le_rfl
    have hps_step : (M.switchAt i htrig).prefixSum i =
        (M.switchAt i htrig).prefixSum j + ((M.switchAt i htrig).val ⟨j, by omega⟩).toInt := by
      have := (M.switchAt i htrig).prefixSum_succ (r := j) (by omega)
      simpa [hji_eq] using this
    rcases htr'.2 with hmem' | ⟨hc0, hc1, hpat⟩
    · have hmem : (⟨j, by omega⟩ : Fin m) ∈ M.edges :=
        (switchAt_edges_mem_of_ne M i htrig (by dsimp only; omega)).mp hmem'
      exact hleast j hji ⟨by omega, Or.inl hmem⟩
    · by_cases hedge : (⟨i, by omega⟩ : Fin m) ∈ M.edges
      · have hidx : (⟨j + 1, htr'.1⟩ : Fin m) = ⟨i, by omega⟩ := Fin.ext hji_eq
        rw [hidx] at hpat
        by_cases h0 : 0 ≤ M.prefixSum i
        · have hvali : (M.switchAt i htrig).val ⟨i, by omega⟩ = .pos := by
            rw [switchAt_val_of_mem M i htrig hedge]; simp [h0]
          rw [hvali] at hpat
          rcases hpat with ⟨_, hcontra, _⟩ | ⟨hjneg, _, hpsj⟩
          · cases hcontra
          · rw [hjneg] at hps_step
            simp only [Tri.toInt] at hps_step
            omega
        · have hvali : (M.switchAt i htrig).val ⟨i, by omega⟩ = .neg := by
            rw [switchAt_val_of_mem M i htrig hedge]; simp [h0]
          rw [hvali] at hpat
          rcases hpat with ⟨hjpos, _, hpsj⟩ | ⟨_, hcontra, _⟩
          · rw [hjpos] at hps_step
            simp only [Tri.toInt] at hps_step
            omega
          · cases hcontra
      · apply hc1
        left
        have hidx : (⟨j + 1, htr'.1⟩ : Fin m) = ⟨i, by omega⟩ := Fin.ext hji_eq
        rw [hidx, switchAt_edges_of_notMem M i htrig hedge]
        exact Finset.mem_insert_self _ _

private theorem switchAt_switchAt {m : ℕ} (M : SignedMatching m) (i : ℕ) (htrig : M.IsTrigger i) :
    (M.switchAt i htrig).switchAt i (switchAt_isTrigger_self M i htrig) = M := by
  have hi : i + 1 < m := htrig.1
  have hps : (M.switchAt i htrig).prefixSum i = M.prefixSum i :=
    switchAt_prefixSum_of_le M i htrig le_rfl
  by_cases hedge : (⟨i, by omega⟩ : Fin m) ∈ M.edges
  · have hnot' : (⟨i, by omega⟩ : Fin m) ∉ (M.switchAt i htrig).edges := by
      rw [switchAt_edges_of_mem M i htrig hedge]; simp
    ext j
    · rw [switchAt_edges_of_notMem _ i _ hnot', switchAt_edges_of_mem M i htrig hedge]
      simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases hjeq : j = ⟨i, by omega⟩
      · subst hjeq; simp [hedge]
      · simp [hjeq]
    · by_cases hj1 : j.val = i
      · have hjeq : j = ⟨i, by omega⟩ := Fin.ext hj1
        rw [hjeq, M.val_covered _ (Or.inl hedge), switchAt_val_of_notMem _ i _ hnot']
        simp
      · by_cases hj2 : j.val = i + 1
        · have hjeq : j = ⟨i + 1, hi⟩ := Fin.ext hj2
          rw [hjeq, M.val_covered _ (Or.inr ⟨⟨i, by omega⟩, hedge, rfl⟩),
            switchAt_val_of_notMem _ i _ hnot']
          simp
        · rw [switchAt_val_of_ne _ i _ hj1 hj2, switchAt_val_of_ne M i htrig hj1 hj2]
  · have hmem' : (⟨i, by omega⟩ : Fin m) ∈ (M.switchAt i htrig).edges := by
      rw [switchAt_edges_of_notMem M i htrig hedge]; exact Finset.mem_insert_self _ _
    ext j
    · rw [switchAt_edges_of_mem _ i _ hmem', switchAt_edges_of_notMem M i htrig hedge]
      simp only [Finset.mem_erase, Finset.mem_insert]
      by_cases hjeq : j = ⟨i, by omega⟩
      · subst hjeq; simp [hedge]
      · simp [hjeq]
    · by_cases hj1 : j.val = i
      · have hjeq : j = ⟨i, by omega⟩ := Fin.ext hj1
        rw [hjeq, switchAt_val_of_mem _ i _ hmem', hps]
        rcases htrig.2 with h | ⟨_, _, ⟨hp, _, h0⟩ | ⟨hn, _, h0⟩⟩
        · exact absurd h hedge
        · simp [hp, h0]
        · simp [hn, show ¬ (0 ≤ M.prefixSum i) by omega]
      · by_cases hj2 : j.val = i + 1
        · have hjeq : j = ⟨i + 1, hi⟩ := Fin.ext hj2
          rw [hjeq, switchAt_val_of_mem _ i _ hmem', hps]
          rcases htrig.2 with h | ⟨_, _, ⟨_, hn, h0⟩ | ⟨_, hp, h0⟩⟩
          · exact absurd h hedge
          · simp [hn, h0]
          · simp [hp, show ¬ (0 ≤ M.prefixSum i) by omega]
        · rw [switchAt_val_of_ne _ i _ hj1 hj2, switchAt_val_of_ne M i htrig hj1 hj2]

/-- General cancellation lemma in `LPoly`: any sign-reversing involution on a finite set sums to `0`. -/
private theorem sum_LPoly_eq_zero_of_involution {α : Type*} [DecidableEq α]
    (s : Finset α) (w : α → LPoly) (f : α → α)
    (hf_mem : ∀ x ∈ s, f x ∈ s)
    (hf_inv : ∀ x ∈ s, f (f x) = x)
    (hf_neg : ∀ x ∈ s, w (f x) = - w x) :
    ∑ x ∈ s, w x = 0 := by
  have h1 : ∑ x ∈ s, w (f x) = ∑ x ∈ s, w x :=
    Finset.sum_bij (fun x _ => f x) hf_mem
      (fun x₁ hx₁ x₂ hx₂ h => by rw [← hf_inv x₁ hx₁, ← hf_inv x₂ hx₂, h])
      (fun y hy => ⟨f y, hf_mem y hy, hf_inv y hy⟩)
      (fun _ _ => rfl)
  have h2 : ∑ x ∈ s, w (f x) = - ∑ x ∈ s, w x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx => hf_neg x hx
  have hneg : ∑ x ∈ s, w x = - ∑ x ∈ s, w x := h1.symm.trans h2
  apply LaurentPolynomial.ext
  intro n
  have hn := congrArg (fun p : LPoly => p.coeff n) hneg
  rw [coeff_neg_LPoly] at hn
  change (∑ x ∈ s, w x).coeff n = 0
  omega

/-- **Signed-Matching Cancellation for Arbitrary Length `m`**:
`E m` equals the generating polynomial of admissible `StepWord m`. -/
theorem E_eq_admissible_stepWords (m : ℕ) :
    E m = ∑ y ∈ (Finset.univ : Finset (StepWord m)).filter StepWord.Admissible, qPow y.endHeight := by
  unfold E
  let Sfree := (Finset.univ : Finset (SignedMatching m)).filter (fun M => M.triggers = ∅)
  let Strig := (Finset.univ : Finset (SignedMatching m)).filter (fun M => M.triggers.Nonempty)
  have hdisj : Disjoint Sfree Strig := by
    rw [Finset.disjoint_left]; intro M h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rw [h1'] at h2'; exact Finset.not_nonempty_empty h2'
  have hunion : (Finset.univ : Finset (SignedMatching m)) = Sfree ∪ Strig := by
    ext M; simp only [Sfree, Strig, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff, Finset.nonempty_iff_ne_empty]
    exact eq_or_ne _ _
  rw [hunion, Finset.sum_union hdisj]
  -- Part 1: triggered pairs cancel to 0 via the least-trigger switch involution
  let switch : SignedMatching m → SignedMatching m := fun M =>
    if h : M.triggers.Nonempty then
      M.switchAt (M.triggers.min' h) (Finset.mem_filter.mp (Finset.min'_mem M.triggers h)).2
    else M
  have hswitch_min : ∀ M (h : M.triggers.Nonempty),
      ∃ h' : (switch M).triggers.Nonempty, (switch M).triggers.min' h' = M.triggers.min' h := by
    intro M h
    let i := M.triggers.min' h
    have hi_mem := Finset.min'_mem M.triggers h
    have hi_lt : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1
    have htrig : M.IsTrigger i := (Finset.mem_filter.mp hi_mem).2
    have hleast : ∀ j < i, ¬ M.IsTrigger j := fun j hj htrj => by
      have hjmem : j ∈ M.triggers := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htrj⟩
      have := Finset.min'_le M.triggers j hjmem
      omega
    have hsw_eq : switch M = M.switchAt i htrig := by simp only [switch, h, ↓reduceDIte]; rfl
    have hi_mem' : i ∈ (switch M).triggers := by
      rw [hsw_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, switchAt_isTrigger_self M i htrig⟩
    refine ⟨⟨i, hi_mem'⟩, le_antisymm (Finset.min'_le _ i hi_mem') ?_⟩
    refine Finset.le_min' _ _ _ fun j hj => ?_
    by_contra hlt
    have hj_tr : (M.switchAt i htrig).IsTrigger j := by
      rw [← hsw_eq]; exact (Finset.mem_filter.mp hj).2
    exact switchAt_no_earlier_trigger M i htrig hleast j (by omega) hj_tr
  have hzero : ∑ M ∈ Strig, M.weight = 0 := by
    refine sum_LPoly_eq_zero_of_involution Strig SignedMatching.weight switch ?_ ?_ ?_
    · intro M hM
      have hne := (Finset.mem_filter.mp hM).2
      rcases hswitch_min M hne with ⟨hne', _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
    · intro M hM
      have hne := (Finset.mem_filter.mp hM).2
      rcases hswitch_min M hne with ⟨hne', hmin_eq⟩
      let i := M.triggers.min' hne
      have htr1 : M.IsTrigger i := (Finset.mem_filter.mp (Finset.min'_mem M.triggers hne)).2
      have hsw1 : switch M = M.switchAt i htr1 := by simp only [switch, hne, ↓reduceDIte]; rfl
      have hsw2 : switch (switch M) = (switch M).switchAt ((switch M).triggers.min' hne')
          (Finset.mem_filter.mp (Finset.min'_mem (switch M).triggers hne')).2 := by
        simp only [switch, hne', ↓reduceDIte]
      have harg : ∀ (N₁ N₂ : SignedMatching m) (a b : ℕ) (ha : N₁.IsTrigger a) (hb : N₂.IsTrigger b),
          N₁ = N₂ → a = b → N₁.switchAt a ha = N₂.switchAt b hb := by
        rintro N₁ _ a _ ha hb rfl rfl; rfl
      rw [hsw2, harg (switch M) (M.switchAt i htr1) _ i _ (switchAt_isTrigger_self M i htr1) hsw1 hmin_eq]
      exact switchAt_switchAt M i htr1
    · intro M hM
      have hne := (Finset.mem_filter.mp hM).2
      dsimp only [switch]
      simp only [hne, ↓reduceDIte]
      exact switchAt_weight M _ _
  rw [hzero, add_zero]
  -- Part 2: trigger-free pairs biject with admissible `StepWord m`
  refine Finset.sum_bij
    (fun M hM =>
      have hempty : M.edges = ∅ := by
        ext i
        simp only [Finset.notMem_empty, iff_false]
        intro hi
        have htr : i.val ∈ M.triggers :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, ⟨M.edges_lt i hi, Or.inl hi⟩⟩
        rw [(Finset.mem_filter.mp hM).2] at htr
        exact Finset.notMem_empty _ htr
      { val := M.val
        even_nonzero := fun p hp => M.val_even_uncovered p
          (by rw [hempty]; rintro (h | ⟨_, h, _⟩) <;> simp at h) hp })
    ?_ ?_ ?_ ?_
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hempty : M.edges = ∅ := by
      ext i; simp only [Finset.notMem_empty, iff_false]; intro hi
      have htr : i.val ∈ M.triggers :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, ⟨M.edges_lt i hi, Or.inl hi⟩⟩
      rw [(Finset.mem_filter.mp hM).2] at htr; exact Finset.notMem_empty _ htr
    intro p hp
    have hnot_tr : ¬ M.IsTrigger p := by
      intro htr
      have hm : p ∈ M.triggers := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htr⟩
      rw [(Finset.mem_filter.mp hM).2] at hm
      exact Finset.notMem_empty _ hm
    have hunc0 : ¬ isCovered M.edges ⟨p, by omega⟩ := by
      rw [hempty]; rintro (h | ⟨_, h, _⟩) <;> simp at h
    have hunc1 : ¬ isCovered M.edges ⟨p + 1, hp⟩ := by
      rw [hempty]; rintro (h | ⟨_, h, _⟩) <;> simp at h
    constructor
    · intro hbad; exact hnot_tr ⟨hp, Or.inr ⟨hunc0, hunc1, Or.inl hbad⟩⟩
    · intro hbad; exact hnot_tr ⟨hp, Or.inr ⟨hunc0, hunc1, Or.inr hbad⟩⟩
  · intro M₁ hM₁ M₂ hM₂ hEq
    have hempty₁ : M₁.edges = ∅ := by
      ext i; simp only [Finset.notMem_empty, iff_false]; intro hi
      have htr : i.val ∈ M₁.triggers :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, ⟨M₁.edges_lt i hi, Or.inl hi⟩⟩
      rw [(Finset.mem_filter.mp hM₁).2] at htr; exact Finset.notMem_empty _ htr
    have hempty₂ : M₂.edges = ∅ := by
      ext i; simp only [Finset.notMem_empty, iff_false]; intro hi
      have htr : i.val ∈ M₂.triggers :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, ⟨M₂.edges_lt i hi, Or.inl hi⟩⟩
      rw [(Finset.mem_filter.mp hM₂).2] at htr; exact Finset.notMem_empty _ htr
    ext j
    · simp [hempty₁, hempty₂]
    · exact congrArg (fun y : StepWord m => y.val j) hEq
  · intro y hy
    have hadm := (Finset.mem_filter.mp hy).2
    let M : SignedMatching m :=
      { edges := ∅
        edges_lt := fun _ h => by simp at h
        edges_disjoint := fun _ h => by simp at h
        val := y.val
        val_covered := fun _ h => by rcases h with h | ⟨_, h, _⟩ <;> simp at h
        val_even_uncovered := fun p _ hp => y.even_nonzero p hp }
    refine ⟨M, ?_, by ext j; rfl⟩
    simp only [Sfree, Finset.mem_filter, Finset.mem_univ, true_and]
    ext p
    simp only [SignedMatching.triggers, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
      iff_false, not_and]
    rintro _ ⟨hp, hmem | ⟨_, _, h1 | h2⟩⟩
    · simp [M] at hmem
    · exact (hadm p hp).1 h1
    · exact (hadm p hp).2 h2
  · intro M hM
    have hempty : M.edges = ∅ := by
      ext i; simp only [Finset.notMem_empty, iff_false]; intro hi
      have htr : i.val ∈ M.triggers :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, ⟨M.edges_lt i hi, Or.inl hi⟩⟩
      rw [(Finset.mem_filter.mp hM).2] at htr; exact Finset.notMem_empty _ htr
    have hcard0 : M.edges.card = 0 := by rw [hempty, Finset.card_empty]
    dsimp only [SignedMatching.weight]
    rw [hcard0, pow_zero, one_mul, ← M.prefixSum_full]
    rfl

/-- **Phase 4 Theorem 3**: For every `k ≥ 1`, `D k` equals the generating polynomial of
admissible UM-words of size `k` (length `2k - 1`). -/
theorem D_eq_admissible_umwords {k : ℕ} (hk : 1 ≤ k) :
    D k = ∑ y ∈ (Finset.univ : Finset (UMWord k)).filter StepWord.Admissible, qPow y.endHeight := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hlen : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  rw [← E_odd_eq_D n, ← hlen]
  exact E_eq_admissible_stepWords (2 * (n + 1) - 1)

/-! ## Theorem 4: Reflection Involution `Phi` on Admissible UM-Words (`k ≥ 2`) -/

/-- Toggle between `.zero` and `.neg` (for events `A` and `T'`). -/
def flipNegZero : Tri → Tri
  | .zero => .neg
  | .neg => .zero
  | .pos => .pos

/-- Toggle between `.zero` and `.pos` (for event `B`). -/
def flipPosZero : Tri → Tri
  | .zero => .pos
  | .pos => .zero
  | .neg => .neg

theorem flipNegZero_invol (t : Tri) : flipNegZero (flipNegZero t) = t := by
  cases t <;> rfl

theorem flipPosZero_invol (t : Tri) : flipPosZero (flipPosZero t) = t := by
  cases t <;> rfl

/-- Event of kind **A** at 0-indexed position `p` (`p` odd, `H_p = 0`, `y_p ∈ {0, -1}`). -/
def EventA {m : ℕ} (y : StepWord m) (p : ℕ) : Prop :=
  ∃ hp : p < m, p % 2 = 1 ∧ y.prefixHeight p = 0 ∧ (y.val ⟨p, hp⟩ = .zero ∨ y.val ⟨p, hp⟩ = .neg)

/-- Event of kind **B** at 0-indexed position `p` (`p` odd, `H_p = -1`, `y_p ∈ {0, +1}`). -/
def EventB {m : ℕ} (y : StepWord m) (p : ℕ) : Prop :=
  ∃ hp : p < m, p % 2 = 1 ∧ y.prefixHeight p = -1 ∧ (y.val ⟨p, hp⟩ = .zero ∨ y.val ⟨p, hp⟩ = .pos)

/-- Event of kind **T** at 0-indexed position `p` (`p` even, `p + 2 < m`, `H_p = 0`,
triple `(y_p, y_{p+1}, y_{p+2}) ∈ {(-1,-1,-1), (+1,0,+1)}`). -/
def EventT {m : ℕ} (y : StepWord m) (p : ℕ) : Prop :=
  ∃ hp2 : p + 2 < m, p % 2 = 0 ∧ y.prefixHeight p = 0 ∧
    ((y.val ⟨p, by omega⟩ = .neg ∧ y.val ⟨p + 1, by omega⟩ = .neg ∧ y.val ⟨p + 2, hp2⟩ = .neg) ∨
     (y.val ⟨p, by omega⟩ = .pos ∧ y.val ⟨p + 1, by omega⟩ = .zero ∧ y.val ⟨p + 2, hp2⟩ = .pos))

/-- Event of kind **T'** at 0-indexed position `p = m - 2` (`m ≥ 3` odd, `H_{m-2} = 1`,
`y_{m-3} = y_{m-1} = -1`, `y_{m-2} ∈ {-1, 0}`). -/
def EventT' {m : ℕ} (y : StepWord m) (p : ℕ) : Prop :=
  ∃ h3 : 3 ≤ m, p = m - 2 ∧ p % 2 = 1 ∧ y.prefixHeight p = 1 ∧
    y.val ⟨m - 3, by omega⟩ = .neg ∧ y.val ⟨m - 1, by omega⟩ = .neg ∧
    (y.val ⟨m - 2, by omega⟩ = .neg ∨ y.val ⟨m - 2, by omega⟩ = .zero)

instance instDecidableEventA {m : ℕ} (y : StepWord m) (p : ℕ) : Decidable (EventA y p) := by
  by_cases hp : p < m
  · exact decidable_of_iff'
      (p % 2 = 1 ∧ y.prefixHeight p = 0 ∧ (y.val ⟨p, hp⟩ = .zero ∨ y.val ⟨p, hp⟩ = .neg))
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨hp, h⟩⟩
  · exact isFalse (fun ⟨h, _⟩ => hp h)

instance instDecidableEventB {m : ℕ} (y : StepWord m) (p : ℕ) : Decidable (EventB y p) := by
  by_cases hp : p < m
  · exact decidable_of_iff'
      (p % 2 = 1 ∧ y.prefixHeight p = -1 ∧ (y.val ⟨p, hp⟩ = .zero ∨ y.val ⟨p, hp⟩ = .pos))
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨hp, h⟩⟩
  · exact isFalse (fun ⟨h, _⟩ => hp h)

instance instDecidableEventT {m : ℕ} (y : StepWord m) (p : ℕ) : Decidable (EventT y p) := by
  by_cases hp2 : p + 2 < m
  · exact decidable_of_iff'
      (p % 2 = 0 ∧ y.prefixHeight p = 0 ∧
        ((y.val ⟨p, by omega⟩ = .neg ∧ y.val ⟨p + 1, by omega⟩ = .neg ∧ y.val ⟨p + 2, hp2⟩ = .neg) ∨
         (y.val ⟨p, by omega⟩ = .pos ∧ y.val ⟨p + 1, by omega⟩ = .zero ∧ y.val ⟨p + 2, hp2⟩ = .pos)))
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨hp2, h⟩⟩
  · exact isFalse (fun ⟨h, _⟩ => hp2 h)

instance instDecidableEventT' {m : ℕ} (y : StepWord m) (p : ℕ) : Decidable (EventT' y p) := by
  by_cases h3 : 3 ≤ m
  · exact decidable_of_iff'
      (p = m - 2 ∧ p % 2 = 1 ∧ y.prefixHeight p = 1 ∧
        y.val ⟨m - 3, by omega⟩ = .neg ∧ y.val ⟨m - 1, by omega⟩ = .neg ∧
        (y.val ⟨m - 2, by omega⟩ = .neg ∨ y.val ⟨m - 2, by omega⟩ = .zero))
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨h3, h⟩⟩
  · exact isFalse (fun ⟨h, _⟩ => h3 h)

/-- Position `p` carries one of the four event kinds `A, B, T, T'`. -/
def HasEvent {m : ℕ} (y : StepWord m) (p : ℕ) : Prop :=
  EventA y p ∨ EventB y p ∨ EventT y p ∨ EventT' y p

instance instDecidableHasEvent {m : ℕ} (y : StepWord m) (p : ℕ) : Decidable (HasEvent y p) :=
  inferInstanceAs (Decidable (EventA y p ∨ EventB y p ∨ EventT y p ∨ EventT' y p))

/-- Finite set of all event positions of `y`. -/
def StepWord.events {m : ℕ} (y : StepWord m) : Finset ℕ :=
  (Finset.range m).filter (HasEvent y)

/-- A word is **event-free** when no position `p < m` carries any event `A, B, T, T'`. -/
def StepWord.EventFree {m : ℕ} (y : StepWord m) : Prop :=
  ∀ p < m, ¬ HasEvent y p

instance instDecidableEventFree {m : ℕ} (y : StepWord m) : Decidable y.EventFree :=
  decidable_of_iff' (∀ p : Fin m, ¬ HasEvent y p.val)
    ⟨fun h p => h p.val p.isLt, fun h p hp => h ⟨p, hp⟩⟩

theorem StepWord.eventFree_iff_events_empty {m : ℕ} (y : StepWord m) :
    y.EventFree ↔ y.events = ∅ := by
  constructor
  · intro h
    ext p
    simp only [StepWord.events, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
      iff_false, not_and]
    exact h p
  · intro h p hp hev
    have hm : p ∈ y.events := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, hev⟩
    rw [h] at hm
    exact Finset.notMem_empty _ hm

/-- Reflection rule `phiAt y p` applied at position `p` carrying an event (for odd `m ≥ 3`). -/
def phiAt {k' : ℕ} (y : StepWord (2 * k' + 3)) (p : ℕ) : StepWord (2 * k' + 3) where
  val := fun i =>
    if EventA y p then
      if i.val < p then y.val i
      else if i.val = p then flipNegZero (y.val i)
      else (y.val i).negate
    else if EventB y p then
      if i.val < p then y.val i
      else if i.val = p then flipPosZero (y.val i)
      else (y.val i).negate
    else if hT : EventT y p then
      if i.val < p then y.val i
      else if i.val = p then (if y.val ⟨p, by have := hT.1; omega⟩ = .neg then .pos else .neg)
      else if i.val = p + 1 then (if y.val ⟨p, by have := hT.1; omega⟩ = .neg then .zero else .neg)
      else if i.val = p + 2 then (if y.val ⟨p, by have := hT.1; omega⟩ = .neg then .pos else .neg)
      else (y.val i).negate
    else if EventT' y p then
      if i.val = p then flipNegZero (y.val i) else y.val i
    else y.val i
  even_nonzero := by
    intro i hi
    have hnz : y.val i ≠ .zero := y.even_nonzero i hi
    have hneg_nz : (y.val i).negate ≠ .zero := by
      cases h : y.val i <;> simp_all [Tri.negate]
    by_cases hA : EventA y p
    · simp only [hA, ↓reduceIte]
      split_ifs with h1 h2
      · exact hnz
      · rcases hA with ⟨_, hodd, _⟩; omega
      · exact hneg_nz
    · by_cases hB : EventB y p
      · simp only [hA, hB, ↓reduceIte]
        split_ifs with h1 h2
        · exact hnz
        · rcases hB with ⟨_, hodd, _⟩; omega
        · exact hneg_nz
      · by_cases hT : EventT y p
        · simp only [hA, hB, hT, ↓reduceIte, ↓reduceDIte]
          split_ifs with h1 h2 h3 h4 h5 h6 h7
          all_goals try exact hnz
          all_goals try exact hneg_nz
          all_goals try (rcases hT with ⟨_, hev, _⟩; omega)
          all_goals decide
        · by_cases hT' : EventT' y p
          · simp only [hA, hB, hT, hT', ↓reduceIte, ↓reduceDIte]
            split_ifs with h1
            · rcases hT' with ⟨_, _, hodd, _⟩; omega
            · exact hnz
          · simp only [hA, hB, hT, hT', ↓reduceIte, ↓reduceDIte]
            exact hnz

/-- Mutual exclusivity of event kinds at any single position `p`. -/
private theorem event_kind_exclusive {m : ℕ} (y : StepWord m) (p : ℕ) :
    (EventA y p → ¬ EventB y p ∧ ¬ EventT y p ∧ ¬ EventT' y p) ∧
    (EventB y p → ¬ EventA y p ∧ ¬ EventT y p ∧ ¬ EventT' y p) ∧
    (EventT y p → ¬ EventA y p ∧ ¬ EventB y p ∧ ¬ EventT' y p) ∧
    (EventT' y p → ¬ EventA y p ∧ ¬ EventB y p ∧ ¬ EventT y p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨_, hp1, hh0, _⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, _, hh1, _⟩; omega
    · rintro ⟨_, hp0, _, _⟩; omega
    · rintro ⟨_, _, _, hh1, _⟩; omega
  · rintro ⟨_, hp1, hh1, _⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, _, hh0, _⟩; omega
    · rintro ⟨_, hp0, _, _⟩; omega
    · rintro ⟨_, _, _, hh2, _⟩; omega
  · rintro ⟨_, hp0, _, _⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, hp1, _, _⟩; omega
    · rintro ⟨_, hp1, _, _⟩; omega
    · rintro ⟨_, _, hp1, _, _⟩; omega
  · rintro ⟨_, _, hp1, hh1, _⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, _, hh0, _⟩; omega
    · rintro ⟨_, _, hh2, _⟩; omega
    · rintro ⟨_, hp0, _, _⟩; omega

/-- Step values for event A, used to compute prefix heights after the toggle at `p`. -/
private theorem phiAt_val_of_A {k' : ℕ} (y : StepWord (2 * k' + 3)) {p : ℕ}
    (hA : EventA y p) (i : Fin (2 * k' + 3)) :
    (phiAt y p).val i =
      if i.val < p then y.val i
      else if i.val = p then flipNegZero (y.val i)
      else (y.val i).negate := by
  unfold phiAt; simp only [hA, ↓reduceIte]

private theorem phiAt_val_of_B {k' : ℕ} (y : StepWord (2 * k' + 3)) {p : ℕ}
    (hB : EventB y p) (i : Fin (2 * k' + 3)) :
    (phiAt y p).val i =
      if i.val < p then y.val i
      else if i.val = p then flipPosZero (y.val i)
      else (y.val i).negate := by
  have hnotA := (event_kind_exclusive y p).2.1 hB |>.1
  unfold phiAt; simp only [hnotA, hB, ↓reduceIte]

private theorem phiAt_val_of_T {k' : ℕ} (y : StepWord (2 * k' + 3)) {p : ℕ}
    (hT : EventT y p) (i : Fin (2 * k' + 3)) :
    (phiAt y p).val i =
      if i.val < p then y.val i
      else if i.val = p then (if y.val ⟨p, by have := hT.1; omega⟩ = .neg then .pos else .neg)
      else if i.val = p + 1 then (if y.val ⟨p, by have := hT.1; omega⟩ = .neg then .zero else .neg)
      else if i.val = p + 2 then (if y.val ⟨p, by have := hT.1; omega⟩ = .neg then .pos else .neg)
      else (y.val i).negate := by
  have ⟨hnotA, hnotB, _⟩ := (event_kind_exclusive y p).2.2.1 hT
  unfold phiAt; simp only [hnotA, hnotB, hT, ↓reduceIte, ↓reduceDIte]

private theorem phiAt_val_of_T' {k' : ℕ} (y : StepWord (2 * k' + 3)) {p : ℕ}
    (hT' : EventT' y p) (i : Fin (2 * k' + 3)) :
    (phiAt y p).val i = if i.val = p then flipNegZero (y.val i) else y.val i := by
  have ⟨hnotA, hnotB, hnotT⟩ := (event_kind_exclusive y p).2.2.2 hT'
  unfold phiAt; simp only [hnotA, hnotB, hnotT, hT', ↓reduceIte, ↓reduceDIte]

private theorem phiAt_val_lt {k' : ℕ} (y : StepWord (2 * k' + 3)) (p : ℕ)
    {i : Fin (2 * k' + 3)} (hi : i.val < p) :
    (phiAt y p).val i = y.val i := by
  by_cases hA : EventA y p
  · rw [phiAt_val_of_A y hA i]; simp [hi]
  · by_cases hB : EventB y p
    · rw [phiAt_val_of_B y hB i]; simp [hi]
    · by_cases hT : EventT y p
      · rw [phiAt_val_of_T y hT i]; simp [hi]
      · by_cases hT' : EventT' y p
        · rw [phiAt_val_of_T' y hT' i]; simp [show i.val ≠ p by omega]
        · unfold phiAt; simp only [hA, hB, hT, hT', ↓reduceIte, ↓reduceDIte]

private theorem phiAt_prefixHeight_le {k' : ℕ} (y : StepWord (2 * k' + 3)) (p : ℕ)
    {r : ℕ} (hr : r ≤ p) :
    (phiAt y p).prefixHeight r = y.prefixHeight r :=
  StepWord.prefixHeight_congr fun i hi => phiAt_val_lt y p (by omega)

/-- For events `A`, `B`, `T`, negating the tail keeps `H_r(z) = -1 - H_r(y)` for all `r ≥ m0`. -/
private theorem prefixHeight_mirror_tail {m : ℕ} (y z : StepWord m) (m0 : ℕ) (_hm0 : m0 ≤ m)
    (hbase : z.prefixHeight m0 = -1 - y.prefixHeight m0)
    (htail : ∀ i : Fin m, m0 ≤ i.val → z.val i = (y.val i).negate) :
    ∀ r, m0 ≤ r → r ≤ m → z.prefixHeight r = -1 - y.prefixHeight r := by
  intro r hr hrm
  obtain ⟨d, rfl⟩ : ∃ d, r = m0 + d := ⟨r - m0, by omega⟩
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    have hlt : m0 + d < m := by omega
    rw [show m0 + (d + 1) = (m0 + d) + 1 by omega,
      z.prefixHeight_succ hlt, y.prefixHeight_succ hlt,
      ih (by omega) (by omega), htail ⟨m0 + d, hlt⟩ (by dsimp only; omega), Tri.toInt_negate]
    ring

/-- At an event, `phiAt` sends the final height `h` to `-1 - h`. Within the word, the same
formula holds for prefix lengths from `p + 1` for A and B and from `p + 3` for T.
For T′ the lemma asserts only the final-height identity. -/
private theorem phiAt_heights_mirror {k' : ℕ} (y : StepWord (2 * k' + 3)) (p : ℕ)
    (hev : HasEvent y p) :
    (phiAt y p).endHeight = -1 - y.endHeight ∧
    (EventA y p → ∀ r, p + 1 ≤ r → r ≤ 2 * k' + 3 →
      (phiAt y p).prefixHeight r = -1 - y.prefixHeight r) ∧
    (EventB y p → ∀ r, p + 1 ≤ r → r ≤ 2 * k' + 3 →
      (phiAt y p).prefixHeight r = -1 - y.prefixHeight r) ∧
    (EventT y p → ∀ r, p + 3 ≤ r → r ≤ 2 * k' + 3 →
      (phiAt y p).prefixHeight r = -1 - y.prefixHeight r) := by
  have hex := event_kind_exclusive y p
  have hA_mir : EventA y p → ∀ r, p + 1 ≤ r → r ≤ 2 * k' + 3 →
      (phiAt y p).prefixHeight r = -1 - y.prefixHeight r := by
    intro hA
    rcases hA with ⟨hp, hpodd, hH, hval⟩
    refine prefixHeight_mirror_tail y (phiAt y p) (p + 1) (by omega) ?_ ?_
    · rw [(phiAt y p).prefixHeight_succ hp, y.prefixHeight_succ hp,
        phiAt_prefixHeight_le y p le_rfl, hH]
      have hzp : (phiAt y p).val ⟨p, hp⟩ = flipNegZero (y.val ⟨p, hp⟩) := by
        unfold phiAt; simp [show EventA y p from ⟨hp, hpodd, hH, hval⟩]
      rw [hzp]
      rcases hval with h | h <;> rw [h] <;> decide
    · intro i hi
      unfold phiAt
      simp [show EventA y p from ⟨hp, hpodd, hH, hval⟩, show ¬ i.val < p by omega,
        show i.val ≠ p by omega]
  have hB_mir : EventB y p → ∀ r, p + 1 ≤ r → r ≤ 2 * k' + 3 →
      (phiAt y p).prefixHeight r = -1 - y.prefixHeight r := by
    intro hB
    have hnotA := (hex.2.1 hB).1
    rcases hB with ⟨hp, hpodd, hH, hval⟩
    refine prefixHeight_mirror_tail y (phiAt y p) (p + 1) (by omega) ?_ ?_
    · rw [(phiAt y p).prefixHeight_succ hp, y.prefixHeight_succ hp,
        phiAt_prefixHeight_le y p le_rfl, hH]
      have hzp : (phiAt y p).val ⟨p, hp⟩ = flipPosZero (y.val ⟨p, hp⟩) := by
        unfold phiAt; simp [hnotA, show EventB y p from ⟨hp, hpodd, hH, hval⟩]
      rw [hzp]
      rcases hval with h | h <;> rw [h] <;> decide
    · intro i hi
      unfold phiAt
      simp [hnotA, show EventB y p from ⟨hp, hpodd, hH, hval⟩, show ¬ i.val < p by omega,
        show i.val ≠ p by omega]
  have hT_mir : EventT y p → ∀ r, p + 3 ≤ r → r ≤ 2 * k' + 3 →
      (phiAt y p).prefixHeight r = -1 - y.prefixHeight r := by
    intro hT
    have ⟨hnotA, hnotB, _⟩ := hex.2.2.1 hT
    rcases hT with ⟨hp2, hpev, hH, htrip⟩
    have hT' : EventT y p := ⟨hp2, hpev, hH, htrip⟩
    refine prefixHeight_mirror_tail y (phiAt y p) (p + 3) (by omega) ?_ ?_
    · rw [(phiAt y p).prefixHeight_succ (by omega : p + 2 < 2 * k' + 3),
          (phiAt y p).prefixHeight_succ (by omega : p + 1 < 2 * k' + 3),
          (phiAt y p).prefixHeight_succ (by omega : p < 2 * k' + 3),
          y.prefixHeight_succ (by omega : p + 2 < 2 * k' + 3),
          y.prefixHeight_succ (by omega : p + 1 < 2 * k' + 3),
          y.prefixHeight_succ (by omega : p < 2 * k' + 3),
          phiAt_prefixHeight_le y p le_rfl, hH]
      rcases htrip with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · have hz0 : (phiAt y p).val ⟨p, by omega⟩ = .pos := by
          unfold phiAt; simp [hnotA, hnotB, hT', h0]
        have hz1 : (phiAt y p).val ⟨p + 1, by omega⟩ = .zero := by
          unfold phiAt; simp [hnotA, hnotB, hT', h0]
        have hz2 : (phiAt y p).val ⟨p + 2, hp2⟩ = .pos := by
          unfold phiAt; simp [hnotA, hnotB, hT', h0]
        rw [hz0, hz1, hz2, h0, h1, h2]; decide
      · have hz0 : (phiAt y p).val ⟨p, by omega⟩ = .neg := by
          unfold phiAt; simp [hnotA, hnotB, hT', h0]
        have hz1 : (phiAt y p).val ⟨p + 1, by omega⟩ = .neg := by
          unfold phiAt; simp [hnotA, hnotB, hT', h0]
        have hz2 : (phiAt y p).val ⟨p + 2, hp2⟩ = .neg := by
          unfold phiAt; simp [hnotA, hnotB, hT', h0]
        rw [hz0, hz1, hz2, h0, h1, h2]; decide
    · intro i hi
      rw [phiAt_val_of_T y hT' i]
      simp [show ¬ i.val < p by omega, show i.val ≠ p by omega,
        show i.val ≠ p + 1 by omega, show i.val ≠ p + 2 by omega]
  refine ⟨?_, hA_mir, hB_mir, hT_mir⟩
  rcases hev with hA | hB | hT | hT'
  · exact hA_mir hA (2 * k' + 3) (by rcases hA with ⟨hp, _⟩; omega) le_rfl
  · exact hB_mir hB (2 * k' + 3) (by rcases hB with ⟨hp, _⟩; omega) le_rfl
  · exact hT_mir hT (2 * k' + 3) (by rcases hT with ⟨hp2, _⟩; omega) le_rfl
  · rcases hT' with ⟨h3, hp_eq, hpodd, hH, hprev, hlast, hmid⟩
    have hT'_full : EventT' y p := ⟨h3, hp_eq, hpodd, hH, hprev, hlast, hmid⟩
    have hp_val : p = 2 * k' + 1 := by omega
    have hHp : y.prefixHeight (2 * k' + 1) = 1 := by rwa [← hp_val]
    unfold StepWord.endHeight
    rw [(phiAt y p).prefixHeight_succ (r := 2 * k' + 2) (by omega),
        (phiAt y p).prefixHeight_succ (r := 2 * k' + 1) (by omega),
        y.prefixHeight_succ (r := 2 * k' + 2) (by omega),
        y.prefixHeight_succ (r := 2 * k' + 1) (by omega),
        phiAt_prefixHeight_le y p (by omega), hHp]
    have hzp : (phiAt y p).val ⟨2 * k' + 1, by omega⟩ = flipNegZero (y.val ⟨2 * k' + 1, by omega⟩) := by
      rw [phiAt_val_of_T' y hT'_full]; simp [hp_val]
    have hzp1 : (phiAt y p).val ⟨2 * k' + 2, by omega⟩ = .neg := by
      rw [phiAt_val_of_T' y hT'_full]
      simpa [show 2 * k' + 2 ≠ p by omega] using hlast
    have hylast : y.val ⟨2 * k' + 2, by omega⟩ = .neg := by simpa using hlast
    have hmid' : y.val ⟨2 * k' + 1, by omega⟩ = .neg ∨ y.val ⟨2 * k' + 1, by omega⟩ = .zero := by
      simpa using hmid
    rw [hzp, hzp1, hylast]
    rcases hmid' with h | h <;> rw [h] <;> decide

/-- **Theorem 4 (ii)**: `phiAt y p` preserves admissibility for every event position `p`. -/
private theorem phiAt_admissible {k' : ℕ} (y : StepWord (2 * k' + 3)) (hadm : y.Admissible)
    (p : ℕ) (hev : HasEvent y p) : (phiAt y p).Admissible := by
  set z := phiAt y p
  have hmir := phiAt_heights_mirror y p hev
  -- Helper for mirrored tail pairs `i ≥ m0` where `z = -y` and `H_i(z) = -1 - H_i(y)`
  have htail_adm : ∀ i (hi : i + 1 < 2 * k' + 3),
      z.val ⟨i, by omega⟩ = (y.val ⟨i, by omega⟩).negate →
      z.val ⟨i + 1, hi⟩ = (y.val ⟨i + 1, hi⟩).negate →
      z.prefixHeight i = -1 - y.prefixHeight i →
      ¬ (z.val ⟨i, by omega⟩ = .pos ∧ z.val ⟨i + 1, hi⟩ = .neg ∧ 0 ≤ z.prefixHeight i) ∧
      ¬ (z.val ⟨i, by omega⟩ = .neg ∧ z.val ⟨i + 1, hi⟩ = .pos ∧ z.prefixHeight i ≤ -1) := by
    intro i hi hv0 hv1 hH
    have hy := hadm i hi
    rw [hv0, hv1, hH]
    constructor
    · rintro ⟨h0, h1, hge⟩
      apply hy.2
      refine ⟨?_, ?_, by omega⟩
      · cases ht : y.val ⟨i, by omega⟩ <;> simp_all [Tri.negate]
      · cases ht : y.val ⟨i + 1, hi⟩ <;> simp_all [Tri.negate]
    · rintro ⟨h0, h1, hle⟩
      apply hy.1
      refine ⟨?_, ?_, by omega⟩
      · cases ht : y.val ⟨i, by omega⟩ <;> simp_all [Tri.negate]
      · cases ht : y.val ⟨i + 1, hi⟩ <;> simp_all [Tri.negate]
  intro i hi
  by_cases hilt : i + 1 < p
  · -- Unchanged prefix pair
    have h0 : z.val ⟨i, by omega⟩ = y.val ⟨i, by omega⟩ := phiAt_val_lt y p (by dsimp only; omega)
    have h1 : z.val ⟨i + 1, hi⟩ = y.val ⟨i + 1, hi⟩ := phiAt_val_lt y p (by dsimp only; omega)
    have hH : z.prefixHeight i = y.prefixHeight i := phiAt_prefixHeight_le y p (by omega)
    rw [h0, h1, hH]; exact hadm i hi
  · rcases hev with hA | hB | hT | hT'
    · -- Kind A
      rcases hA with ⟨hp, hpodd, hH, hval⟩
      have hA_full : EventA y p := ⟨hp, hpodd, hH, hval⟩
      by_cases hi_prev : i + 1 = p
      · -- `i = p - 1`, `H_z(i) = H_y(i) = - y_i`, `y_i ∈ {±1}`
        have hz0 : z.val ⟨i, by omega⟩ = y.val ⟨i, by omega⟩ := phiAt_val_lt y p (by dsimp only; omega)
        have hHz : z.prefixHeight i = y.prefixHeight i := phiAt_prefixHeight_le y p (by omega)
        have hstep : y.prefixHeight p = y.prefixHeight i + (y.val ⟨i, by omega⟩).toInt := by
          have := y.prefixHeight_succ (r := i) (by omega)
          simpa [hi_prev] using this
        have hnz : y.val ⟨i, by omega⟩ ≠ .zero := y.even_nonzero ⟨i, by omega⟩ (by dsimp only; omega)
        rw [hz0, hHz]
        cases hyt : y.val ⟨i, by omega⟩ with
        | zero => exact absurd hyt hnz
        | pos =>
          rw [hyt] at hstep; simp only [Tri.toInt] at hstep
          constructor
          · rintro ⟨_, _, hge⟩; omega
          · rintro ⟨hcontra, _, _⟩; cases hcontra
        | neg =>
          rw [hyt] at hstep; simp only [Tri.toInt] at hstep
          constructor
          · rintro ⟨hcontra, _, _⟩; cases hcontra
          · rintro ⟨_, _, hle⟩; omega
      · by_cases hi_eq : i = p
        · -- `i = p`: `H_z(p) = 0`, `z_p ∈ {0, -1}`
          subst hi_eq
          have hHz : z.prefixHeight i = 0 := by rw [phiAt_prefixHeight_le y i le_rfl, hH]
          have hzp : z.val ⟨i, by omega⟩ = flipNegZero (y.val ⟨i, hp⟩) := by
            dsimp only [z]; rw [phiAt_val_of_A y hA_full]; simp
          rw [hHz, hzp]
          rcases hval with h | h <;> rw [h] <;> simp [flipNegZero]
        · -- `i ≥ p + 1`: mirrored tail
          refine htail_adm i hi ?_ ?_ (hmir.2.1 hA_full i (by omega) (by omega))
          · dsimp only [z]; rw [phiAt_val_of_A y hA_full]
            simp [show ¬ i < p by omega, show i ≠ p by omega]
          · dsimp only [z]; rw [phiAt_val_of_A y hA_full]
            simp [show ¬ i + 1 < p by omega, show i + 1 ≠ p by omega]
    · -- Kind B
      rcases hB with ⟨hp, hpodd, hH, hval⟩
      have hB_full : EventB y p := ⟨hp, hpodd, hH, hval⟩
      by_cases hi_prev : i + 1 = p
      · have hz0 : z.val ⟨i, by omega⟩ = y.val ⟨i, by omega⟩ := phiAt_val_lt y p (by dsimp only; omega)
        have hHz : z.prefixHeight i = y.prefixHeight i := phiAt_prefixHeight_le y p (by omega)
        have hstep : y.prefixHeight p = y.prefixHeight i + (y.val ⟨i, by omega⟩).toInt := by
          have := y.prefixHeight_succ (r := i) (by omega)
          simpa [hi_prev] using this
        have hnz : y.val ⟨i, by omega⟩ ≠ .zero := y.even_nonzero ⟨i, by omega⟩ (by dsimp only; omega)
        rw [hz0, hHz]
        cases hyt : y.val ⟨i, by omega⟩ with
        | zero => exact absurd hyt hnz
        | pos =>
          rw [hyt] at hstep; simp only [Tri.toInt] at hstep
          constructor
          · rintro ⟨_, _, hge⟩; omega
          · rintro ⟨hcontra, _, _⟩; cases hcontra
        | neg =>
          rw [hyt] at hstep; simp only [Tri.toInt] at hstep
          constructor
          · rintro ⟨hcontra, _, _⟩; cases hcontra
          · rintro ⟨_, _, hle⟩; omega
      · by_cases hi_eq : i = p
        · subst hi_eq
          have hHz : z.prefixHeight i = -1 := by rw [phiAt_prefixHeight_le y i le_rfl, hH]
          have hzp : z.val ⟨i, by omega⟩ = flipPosZero (y.val ⟨i, hp⟩) := by
            dsimp only [z]; rw [phiAt_val_of_B y hB_full]; simp
          rw [hHz, hzp]
          rcases hval with h | h <;> rw [h] <;> simp [flipPosZero]
        · refine htail_adm i hi ?_ ?_ (hmir.2.2.1 hB_full i (by omega) (by omega))
          · dsimp only [z]; rw [phiAt_val_of_B y hB_full]
            simp [show ¬ i < p by omega, show i ≠ p by omega]
          · dsimp only [z]; rw [phiAt_val_of_B y hB_full]
            simp [show ¬ i + 1 < p by omega, show i + 1 ≠ p by omega]
    · -- Kind T
      rcases hT with ⟨hp2, hpev, hH, htrip⟩
      have hT_full : EventT y p := ⟨hp2, hpev, hH, htrip⟩
      by_cases hi_prev : i + 1 = p
      · have hz0 : z.val ⟨i, by omega⟩ = y.val ⟨i, by omega⟩ := phiAt_val_lt y p (by dsimp only; omega)
        have hHz : z.prefixHeight i = y.prefixHeight i := phiAt_prefixHeight_le y p (by omega)
        have hstep : y.prefixHeight p = y.prefixHeight i + (y.val ⟨i, by omega⟩).toInt := by
          have := y.prefixHeight_succ (r := i) (by omega)
          simpa [hi_prev] using this
        rw [hz0, hHz]
        cases hyt : y.val ⟨i, by omega⟩ with
        | zero => simp
        | pos =>
          rw [hyt] at hstep; simp only [Tri.toInt] at hstep
          constructor
          · rintro ⟨_, _, hge⟩; omega
          · rintro ⟨hcontra, _, _⟩; cases hcontra
        | neg =>
          rw [hyt] at hstep; simp only [Tri.toInt] at hstep
          constructor
          · rintro ⟨hcontra, _, _⟩; cases hcontra
          · rintro ⟨_, _, hle⟩; omega
      · by_cases hi0 : i = p
        · subst hi0
          rcases htrip with ⟨h0, _, _⟩ | ⟨h0, _, _⟩
          · have hz0 : z.val ⟨i, by omega⟩ = .pos := by
              dsimp only [z]; rw [phiAt_val_of_T y hT_full]; simp [h0]
            have hz1 : z.val ⟨i + 1, hi⟩ = .zero := by
              dsimp only [z]; rw [phiAt_val_of_T y hT_full]; simp [h0]
            rw [hz0, hz1]; simp
          · have hz0 : z.val ⟨i, by omega⟩ = .neg := by
              dsimp only [z]; rw [phiAt_val_of_T y hT_full]; simp [h0]
            have hz1 : z.val ⟨i + 1, hi⟩ = .neg := by
              dsimp only [z]; rw [phiAt_val_of_T y hT_full]; simp [h0]
            rw [hz0, hz1]; simp
        · by_cases hi1 : i = p + 1
          · subst hi1
            rcases htrip with ⟨h0, _, _⟩ | ⟨h0, _, _⟩
            · have hz1 : z.val ⟨p + 1, by omega⟩ = .zero := by
                dsimp only [z]; rw [phiAt_val_of_T y hT_full]; simp [h0]
              have hz2 : z.val ⟨p + 1 + 1, hi⟩ = .pos := by
                dsimp only [z]; rw [phiAt_val_of_T y hT_full]
                simp [show ¬ (p + 1 + 1 < p) by omega, h0]
              rw [hz1, hz2]; simp
            · have hz1 : z.val ⟨p + 1, by omega⟩ = .neg := by
                dsimp only [z]; rw [phiAt_val_of_T y hT_full]; simp [h0]
              have hz2 : z.val ⟨p + 1 + 1, hi⟩ = .neg := by
                dsimp only [z]; rw [phiAt_val_of_T y hT_full]
                simp [show ¬ (p + 1 + 1 < p) by omega, h0]
              rw [hz1, hz2]; simp
          · by_cases hi2 : i = p + 2
            · subst hi2
              have hz3 : z.val ⟨p + 2 + 1, hi⟩ = (y.val ⟨p + 2 + 1, hi⟩).negate := by
                dsimp only [z]; rw [phiAt_val_of_T y hT_full]
                simp [show ¬ p + 2 + 1 < p by omega, show p + 2 + 1 ≠ p by omega]
              have hy_adm2 := hadm (p + 2) hi
              rcases htrip with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
              · have hz2 : z.val ⟨p + 2, by omega⟩ = .pos := by
                  dsimp only [z]; rw [phiAt_val_of_T y hT_full]; simp [h0]
                have hyH2 : y.prefixHeight (p + 2) = -2 := by
                  rw [y.prefixHeight_succ (by omega : p + 1 < 2 * k' + 3),
                      y.prefixHeight_succ (by omega : p < 2 * k' + 3), hH, h0, h1]; decide
                rw [hz2, hz3]
                constructor
                · rintro ⟨_, hneg, _⟩
                  have hy3 : y.val ⟨p + 2 + 1, hi⟩ = .pos := by
                    cases ht : y.val ⟨p + 2 + 1, hi⟩ <;> simp_all [Tri.negate]
                  exact hy_adm2.2 ⟨h2, hy3, by omega⟩
                · rintro ⟨hcontra, _, _⟩; cases hcontra
              · have hz2 : z.val ⟨p + 2, by omega⟩ = .neg := by
                  dsimp only [z]; rw [phiAt_val_of_T y hT_full]; simp [h0]
                have hyH2 : y.prefixHeight (p + 2) = 1 := by
                  rw [y.prefixHeight_succ (by omega : p + 1 < 2 * k' + 3),
                      y.prefixHeight_succ (by omega : p < 2 * k' + 3), hH, h0, h1]; decide
                rw [hz2, hz3]
                constructor
                · rintro ⟨hcontra, _, _⟩; cases hcontra
                · rintro ⟨_, hpos, _⟩
                  have hy3 : y.val ⟨p + 2 + 1, hi⟩ = .neg := by
                    cases ht : y.val ⟨p + 2 + 1, hi⟩ <;> simp_all [Tri.negate]
                  exact hy_adm2.1 ⟨h2, hy3, by omega⟩
            · -- `i ≥ p + 3`: mirrored tail
              refine htail_adm i hi ?_ ?_ (hmir.2.2.2 hT_full i (by omega) (by omega))
              · dsimp only [z]; rw [phiAt_val_of_T y hT_full]
                simp [show ¬ i < p by omega, show i ≠ p by omega,
                  show i ≠ p + 1 by omega, show i ≠ p + 2 by omega]
              · dsimp only [z]; rw [phiAt_val_of_T y hT_full]
                simp [show ¬ i + 1 < p by omega, show i + 1 ≠ p by omega, hi0, hi1]
    · -- Kind T' (`p = 2*k' + 1`, only `i = p - 1` and `i = p` remain!)
      rcases hT' with ⟨h3, hp_eq, hpodd, hH, hprev, hlast, hmid⟩
      have hT'_full : EventT' y p := ⟨h3, hp_eq, hpodd, hH, hprev, hlast, hmid⟩
      have hzp_eq : z.val ⟨p, by omega⟩ = flipNegZero (y.val ⟨p, by omega⟩) := by
        dsimp only [z]; rw [phiAt_val_of_T' y hT'_full]; simp
      have hzp_le : z.val ⟨p, by omega⟩ = .neg ∨ z.val ⟨p, by omega⟩ = .zero := by
        rw [hzp_eq]
        have hidx : (⟨p, by omega⟩ : Fin (2 * k' + 3)) = ⟨2 * k' + 3 - 2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]
        rcases hmid with h | h <;> rw [h] <;> simp [flipNegZero]
      by_cases hi_prev : i + 1 = p
      · have hz0 : z.val ⟨i, by omega⟩ = .neg := by
          rw [phiAt_val_lt y p (by dsimp only; omega)]
          have hidx : (⟨i, by omega⟩ : Fin (2 * k' + 3)) = ⟨2 * k' + 3 - 3, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx]; exact hprev
        have hz1 : z.val ⟨i + 1, hi⟩ = z.val ⟨p, by omega⟩ := by
          congr 1; exact Fin.ext hi_prev
        rw [hz0, hz1]
        rcases hzp_le with h | h <;> rw [h] <;> simp
      · have hi_eq : i = p := by omega
        subst hi_eq
        have hz1 : z.val ⟨i + 1, hi⟩ = .neg := by
          have : z.val ⟨i + 1, hi⟩ = y.val ⟨i + 1, hi⟩ := by
            dsimp only [z]; rw [phiAt_val_of_T' y hT'_full]; simp
          rw [this]
          have hidx : (⟨i + 1, hi⟩ : Fin (2 * k' + 3)) = ⟨2 * k' + 3 - 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx]; exact hlast
        rw [hz1]
        rcases hzp_le with h | h <;> rw [h] <;> simp

/-- **Theorem 4 (iii)**: At the least event `p` of `y`, `phiAt y p` has the exact same kind
of event at `p`, no event before `p`, and applying `phiAt · p` again recovers `y`. -/
private theorem phiAt_least_event_and_invol {k' : ℕ} (y : StepWord (2 * k' + 3)) (p : ℕ)
    (hev : HasEvent y p) (hleast : ∀ q < p, ¬ HasEvent y q) :
    HasEvent (phiAt y p) p ∧
    (∀ q < p, ¬ HasEvent (phiAt y p) q) ∧
    phiAt (phiAt y p) p = y := by
  set z := phiAt y p
  have hH_p : z.prefixHeight p = y.prefixHeight p := phiAt_prefixHeight_le y p le_rfl
  -- Part A: `z` has the SAME kind at `p`
  have hsameA : EventA y p → EventA z p := by
    rintro ⟨hp, hpodd, hH, hval⟩
    have hA_full : EventA y p := ⟨hp, hpodd, hH, hval⟩
    refine ⟨hp, hpodd, by rw [hH_p, hH], ?_⟩
    have hzp : z.val ⟨p, hp⟩ = flipNegZero (y.val ⟨p, hp⟩) := by
      dsimp only [z]; rw [phiAt_val_of_A y hA_full]; simp
    rw [hzp]
    rcases hval with h | h <;> rw [h] <;> simp [flipNegZero]
  have hsameB : EventB y p → EventB z p := by
    intro hB
    rcases hB with ⟨hp, hpodd, hH, hval⟩
    have hB_full : EventB y p := ⟨hp, hpodd, hH, hval⟩
    refine ⟨hp, hpodd, by rw [hH_p, hH], ?_⟩
    have hzp : z.val ⟨p, hp⟩ = flipPosZero (y.val ⟨p, hp⟩) := by
      dsimp only [z]; rw [phiAt_val_of_B y hB_full]; simp
    rw [hzp]
    rcases hval with h | h <;> rw [h] <;> simp [flipPosZero]
  have hsameT : EventT y p → EventT z p := by
    intro hT
    rcases hT with ⟨hp2, hpev, hH, htrip⟩
    have hT_full : EventT y p := ⟨hp2, hpev, hH, htrip⟩
    refine ⟨hp2, hpev, by rw [hH_p, hH], ?_⟩
    rcases htrip with ⟨h0, _, _⟩ | ⟨h0, _, _⟩
    · right
      dsimp only [z]; rw [phiAt_val_of_T y hT_full, phiAt_val_of_T y hT_full, phiAt_val_of_T y hT_full]
      simp [h0]
    · left
      dsimp only [z]; rw [phiAt_val_of_T y hT_full, phiAt_val_of_T y hT_full, phiAt_val_of_T y hT_full]
      simp [h0]
  have hsameT' : EventT' y p → EventT' z p := by
    intro hT'
    rcases hT' with ⟨h3, hp_eq, hpodd, hH, hprev, hlast, hmid⟩
    have hT'_full : EventT' y p := ⟨h3, hp_eq, hpodd, hH, hprev, hlast, hmid⟩
    refine ⟨h3, hp_eq, hpodd, by rw [hH_p, hH], ?_, ?_, ?_⟩
    · rw [phiAt_val_lt y p (by dsimp only; omega)]; exact hprev
    · have : z.val ⟨2 * k' + 3 - 1, by omega⟩ = y.val ⟨2 * k' + 3 - 1, by omega⟩ := by
        dsimp only [z]; rw [phiAt_val_of_T' y hT'_full]; simp [show 2 * k' + 2 ≠ p by omega]
      rw [this]; exact hlast
    · have hzp : z.val ⟨2 * k' + 3 - 2, by omega⟩ = flipNegZero (y.val ⟨2 * k' + 3 - 2, by omega⟩) := by
        dsimp only [z]; rw [phiAt_val_of_T' y hT'_full]; simp [show 2 * k' + 3 - 2 = p by omega]
      rw [hzp]
      rcases hmid with h | h <;> rw [h] <;> simp [flipNegZero]
  have hzev : HasEvent z p := by
    rcases hev with hA | hB | hT | hT'
    · exact Or.inl (hsameA hA)
    · exact Or.inr (Or.inl (hsameB hB))
    · exact Or.inr (Or.inr (Or.inl (hsameT hT)))
    · exact Or.inr (Or.inr (Or.inr (hsameT' hT')))
  -- Part B: `z` has no event before `p`
  have hno_earlier : ∀ q < p, ¬ HasEvent z q := by
    intro q hqp hevq
    have hp_lt_m : p < 2 * k' + 3 := by
      rcases hev with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
    have hH_q : z.prefixHeight q = y.prefixHeight q := phiAt_prefixHeight_le y p (by omega)
    have hval_q : z.val ⟨q, by omega⟩ = y.val ⟨q, by omega⟩ := phiAt_val_lt y p hqp
    rcases hevq with ⟨hq, hqodd, hHq, hqval⟩ | ⟨hq, hqodd, hHq, hqval⟩ |
      ⟨hq2, hqev, hHq, hqtrip⟩ | ⟨_, hq_eq, _, _, _, _, _⟩
    · exact hleast q hqp (Or.inl ⟨hq, hqodd, by rwa [← hH_q], by rwa [← hval_q]⟩)
    · exact hleast q hqp (Or.inr (Or.inl ⟨hq, hqodd, by rwa [← hH_q], by rwa [← hval_q]⟩))
    · -- Event T at `q < p` in `z`
      by_cases hq2p : q + 2 < p
      · have hv1 : z.val ⟨q + 1, by omega⟩ = y.val ⟨q + 1, by omega⟩ := phiAt_val_lt y p (by dsimp only; omega)
        have hv2 : z.val ⟨q + 2, hq2⟩ = y.val ⟨q + 2, hq2⟩ := phiAt_val_lt y p hq2p
        exact hleast q hqp (Or.inr (Or.inr (Or.inl
          ⟨hq2, hqev, by rwa [← hH_q], by rwa [← hval_q, ← hv1, ← hv2]⟩)))
      · -- `q < p ≤ q + 2` and `q` is even
        rw [hH_q] at hHq
        rcases hev with ⟨hp, hpodd, hHp, _⟩ | ⟨hp, hpodd, hHp, hvalB⟩ |
          ⟨hp2, hpev, hHp, _⟩ | ⟨_, hp_eq, hpodd, hHp, hprev, _, _⟩
        · have hqp1 : q + 1 = p := by omega
          have hstep : y.prefixHeight p = y.prefixHeight q + (y.val ⟨q, by omega⟩).toInt := by
            have := y.prefixHeight_succ (r := q) (by omega); simpa [hqp1] using this
          have hnz : y.val ⟨q, by omega⟩ ≠ .zero := y.even_nonzero ⟨q, by omega⟩ hqev
          cases hyt : y.val ⟨q, by omega⟩ with
          | zero => exact absurd hyt hnz
          | pos => rw [hyt, hHq, hHp] at hstep; simp [Tri.toInt] at hstep
          | neg => rw [hyt, hHq, hHp] at hstep; simp [Tri.toInt] at hstep
        · have hqp1 : q + 1 = p := by omega
          have hstep : y.prefixHeight p = y.prefixHeight q + (y.val ⟨q, by omega⟩).toInt := by
            have := y.prefixHeight_succ (r := q) (by omega); simpa [hqp1] using this
          have hyq_neg : y.val ⟨q, by omega⟩ = .neg := by
            cases hyt : y.val ⟨q, by omega⟩ with
            | neg => rfl
            | zero => rw [hyt, hHq, hHp] at hstep; simp [Tri.toInt] at hstep
            | pos => rw [hyt, hHq, hHp] at hstep; simp [Tri.toInt] at hstep
          have hzq_neg : z.val ⟨q, by omega⟩ = .neg := hval_q.trans hyq_neg
          have hzp_neg : z.val ⟨p, hp⟩ = .neg := by
            have hidx : (⟨q + 1, by omega⟩ : Fin (2 * k' + 3)) = ⟨p, hp⟩ := Fin.ext hqp1
            rw [← hidx]
            rcases hqtrip with ⟨_, h1, _⟩ | ⟨h0, _, _⟩
            · exact h1
            · rw [hzq_neg] at h0; cases h0
          have hB_full : EventB y p := ⟨hp, hpodd, hHp, hvalB⟩
          have hzp_val : z.val ⟨p, hp⟩ = flipPosZero (y.val ⟨p, hp⟩) := by
            dsimp only [z]; rw [phiAt_val_of_B y hB_full]; simp
          rw [hzp_val] at hzp_neg
          rcases hvalB with h | h <;> rw [h] at hzp_neg <;> cases hzp_neg
        · have hqp2 : q + 2 = p := by omega
          have hv1 : z.val ⟨q + 1, by omega⟩ = y.val ⟨q + 1, by omega⟩ := phiAt_val_lt y p (by dsimp only; omega)
          have hstep : y.prefixHeight p =
              y.prefixHeight q + (y.val ⟨q, by omega⟩).toInt + (y.val ⟨q + 1, by omega⟩).toInt := by
            have h1 := y.prefixHeight_succ (r := q + 1) (by omega)
            have h0 := y.prefixHeight_succ (r := q) (by omega)
            rw [h0] at h1
            simpa [hqp2] using h1
          rw [hHq, hHp] at hstep
          rcases hqtrip with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩
          · rw [← hval_q, h0, ← hv1, h1] at hstep; simp [Tri.toInt] at hstep
          · rw [← hval_q, h0, ← hv1, h1] at hstep; simp [Tri.toInt] at hstep
        · have hqp1 : q + 1 = p := by omega
          have hstep : y.prefixHeight p = y.prefixHeight q + (y.val ⟨q, by omega⟩).toInt := by
            have := y.prefixHeight_succ (r := q) (by omega); simpa [hqp1] using this
          have hidx : (⟨q, by omega⟩ : Fin (2 * k' + 3)) = ⟨2 * k' + 3 - 3, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx, hprev, hHq, hHp] at hstep
          simp [Tri.toInt] at hstep
    · -- Event T' at `q = m - 2 < p`: then `p = m - 1` cannot carry any event!
      rcases hev with ⟨hp, hpodd, _⟩ | ⟨hp, hpodd, _⟩ | ⟨hp2, _⟩ | ⟨_, hp_eq, _⟩ <;> omega
  -- Part C: `phiAt z p = y`
  have hinvol : phiAt z p = y := by
    rcases hev with hA | hB | hT | hT'
    · have hzA := hsameA hA
      ext i
      rw [phiAt_val_of_A z hzA i, phiAt_val_of_A y hA i]
      split_ifs
      · rfl
      · exact flipNegZero_invol _
      · exact Tri.negate_negate _
    · have hzB := hsameB hB
      ext i
      rw [phiAt_val_of_B z hzB i, phiAt_val_of_B y hB i]
      split_ifs
      · rfl
      · exact flipPosZero_invol _
      · exact Tri.negate_negate _
    · have hzT := hsameT hT
      rcases hT with ⟨hp2, hpev, hH, htrip⟩
      have hT_full : EventT y p := ⟨hp2, hpev, hH, htrip⟩
      have hzp_eq : z.val ⟨p, by omega⟩ = if y.val ⟨p, by omega⟩ = .neg then .pos else .neg := by
        dsimp only [z]; rw [phiAt_val_of_T y hT_full]; simp
      ext i
      rw [phiAt_val_of_T z hzT i]
      by_cases hi_lt : i.val < p
      · simp only [hi_lt, ↓reduceIte]; exact phiAt_val_lt y p hi_lt
      · by_cases hi0 : i.val = p
        · have hieq : i = ⟨p, by omega⟩ := Fin.ext hi0
          rw [hieq]
          rcases htrip with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> simp [hzp_eq, h0]
        · by_cases hi1 : i.val = p + 1
          · have hieq : i = ⟨p + 1, by omega⟩ := Fin.ext hi1
            rw [hieq]
            rcases htrip with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ <;> simp [hzp_eq, h0, h1]
          · by_cases hi2 : i.val = p + 2
            · have hieq : i = ⟨p + 2, hp2⟩ := Fin.ext hi2
              rw [hieq]
              rcases htrip with ⟨h0, _, h2⟩ | ⟨h0, _, h2⟩ <;> simp [hzp_eq, h0, h2]
            · simp only [hi_lt, hi0, hi1, hi2, ↓reduceIte]
              dsimp only [z]; rw [phiAt_val_of_T y hT_full i]
              simp only [hi_lt, hi0, hi1, hi2, ↓reduceIte, Tri.negate_negate]
    · have hzT' := hsameT' hT'
      ext i
      rw [phiAt_val_of_T' z hzT' i, phiAt_val_of_T' y hT' i]
      split_ifs
      · exact flipNegZero_invol _
      · rfl
  exact ⟨hzev, hno_earlier, hinvol⟩

/-- **Theorem 4 (iv)**: Every event-free admissible UM-word of size `k ≥ 2` (`length = 2k' + 3`)
has all prefix heights `≥ 0`. -/
theorem prefixHeight_nonneg_of_eventFree {k' : ℕ} (y : StepWord (2 * k' + 3))
    (hadm : y.Admissible) (hef : y.EventFree) :
    ∀ r ≤ 2 * k' + 3, 0 ≤ y.prefixHeight r := by
  by_contra hneg
  push Not at hneg
  let Sneg : Finset ℕ := (Finset.range (2 * k' + 4)).filter (fun r => y.prefixHeight r < 0)
  have hne : Sneg.Nonempty := by
    rcases hneg with ⟨r, hr, hlt⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩⟩
  let r₀ := Sneg.min' hne
  have hr₀_mem := Finset.min'_mem Sneg hne
  have hr₀_le : r₀ ≤ 2 * k' + 3 := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hr₀_mem).1; omega
  have hr₀_neg : y.prefixHeight r₀ < 0 := (Finset.mem_filter.mp hr₀_mem).2
  have hr₀_pos : 1 ≤ r₀ := by
    by_contra h0
    have : r₀ = 0 := by omega
    rw [this, y.prefixHeight_zero] at hr₀_neg
    omega
  let p := r₀ - 1
  have hp_lt : p < 2 * k' + 3 := by omega
  have hp_nonneg : 0 ≤ y.prefixHeight p := by
    by_contra hlt
    have hp_mem : p ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    have := Finset.min'_le Sneg p hp_mem
    omega
  have hstep : y.prefixHeight r₀ = y.prefixHeight p + (y.val ⟨p, hp_lt⟩).toInt := by
    have := y.prefixHeight_succ hp_lt
    simpa [show p + 1 = r₀ by omega] using this
  have hval_p : y.val ⟨p, hp_lt⟩ = .neg := by
    cases h : y.val ⟨p, hp_lt⟩ with
    | neg => rfl
    | zero => rw [h] at hstep; simp [Tri.toInt] at hstep; omega
    | pos => rw [h] at hstep; simp [Tri.toInt] at hstep; omega
  have hH_p : y.prefixHeight p = 0 := by
    rw [hval_p] at hstep; simp [Tri.toInt] at hstep; omega
  have hH_p1 : y.prefixHeight (p + 1) = -1 := by
    rw [y.prefixHeight_succ hp_lt, hH_p, hval_p]; decide
  by_cases hp_odd : p % 2 = 1
  · exact hef p hp_lt (Or.inl ⟨hp_lt, hp_odd, hH_p, Or.inr hval_p⟩)
  · by_cases hp2 : p + 2 < 2 * k' + 3
    · cases h1 : y.val ⟨p + 1, by omega⟩ with
      | zero =>
        exact hef (p + 1) (by omega)
          (Or.inr (Or.inl ⟨by omega, by omega, hH_p1, Or.inl h1⟩))
      | pos =>
        exact hef (p + 1) (by omega)
          (Or.inr (Or.inl ⟨by omega, by omega, hH_p1, Or.inr h1⟩))
      | neg =>
        have hnz2 : y.val ⟨p + 2, hp2⟩ ≠ .zero := y.even_nonzero ⟨p + 2, hp2⟩ (by dsimp only; omega)
        cases h2 : y.val ⟨p + 2, hp2⟩ with
        | zero => exact absurd h2 hnz2
        | pos => exact (hadm (p + 1) hp2).2 ⟨h1, h2, by omega⟩
        | neg =>
          exact hef p hp_lt
            (Or.inr (Or.inr (Or.inl ⟨hp2, by omega, hH_p, Or.inl ⟨hval_p, h1, h2⟩⟩)))
    · -- `p = 2 * k' + 2 = m - 1`
      have hp_last : p = 2 * k' + 2 := by omega
      have hprev_nonneg : 0 ≤ y.prefixHeight (p - 1) := by
        by_contra hlt
        have hm : p - 1 ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        have := Finset.min'_le Sneg (p - 1) hm
        omega
      have hstep_prev : y.prefixHeight p =
          y.prefixHeight (p - 1) + (y.val ⟨p - 1, by omega⟩).toInt := by
        have := y.prefixHeight_succ (r := p - 1) (by omega)
        simpa [show p - 1 + 1 = p by omega] using this
      cases hm1 : y.val ⟨p - 1, by omega⟩ with
      | pos =>
        rw [hm1, hH_p] at hstep_prev; simp [Tri.toInt] at hstep_prev; omega
      | zero =>
        rw [hm1, hH_p] at hstep_prev; simp [Tri.toInt] at hstep_prev
        exact hef (p - 1) (by omega) (Or.inl ⟨by omega, by omega, by omega, Or.inl hm1⟩)
      | neg =>
        rw [hm1, hH_p] at hstep_prev; simp [Tri.toInt] at hstep_prev
        have hH_prev : y.prefixHeight (p - 1) = 1 := by omega
        have hnz_m2 : y.val ⟨p - 2, by omega⟩ ≠ .zero := y.even_nonzero ⟨p - 2, by omega⟩ (by dsimp only; omega)
        have hstep_m2 : y.prefixHeight (p - 1) =
            y.prefixHeight (p - 2) + (y.val ⟨p - 2, by omega⟩).toInt := by
          have := y.prefixHeight_succ (r := p - 2) (by omega)
          simpa [show p - 2 + 1 = p - 1 by omega] using this
        cases hm2 : y.val ⟨p - 2, by omega⟩ with
        | zero => exact absurd hm2 hnz_m2
        | pos =>
          rw [hm2, hH_prev] at hstep_m2; simp [Tri.toInt] at hstep_m2
          have h1' : y.val ⟨p - 2 + 1, by omega⟩ = .neg := by
            have hidx : (⟨p - 2 + 1, by omega⟩ : Fin (2 * k' + 3)) = ⟨p - 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx]; exact hm1
          exact (hadm (p - 2) (by omega)).1 ⟨hm2, h1', by omega⟩
        | neg =>
          apply hef (p - 1) (by omega)
          refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, hH_prev, ?_, ?_, ?_⟩))
          · have hidx : (⟨2 * k' + 3 - 3, by omega⟩ : Fin (2 * k' + 3)) = ⟨p - 2, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx]; exact hm2
          · have hidx : (⟨2 * k' + 3 - 1, by omega⟩ : Fin (2 * k' + 3)) = ⟨p, hp_lt⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx]; exact hval_p
          · left
            have hidx : (⟨2 * k' + 3 - 2, by omega⟩ : Fin (2 * k' + 3)) = ⟨p - 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx]; exact hm1

/-- Five conditions characterizing event-free admissible UM-words for `k ≥ 2` (Phase 4 Theorem 4). -/
def StepWord.SatisfiesCond14 {k' : ℕ} (y : StepWord (2 * k' + 3)) : Prop :=
  (∀ r ≤ 2 * k' + 3, 0 ≤ y.prefixHeight r) ∧
  (∀ p (hp : p + 1 < 2 * k' + 3), ¬ (y.val ⟨p, by omega⟩ = .pos ∧ y.val ⟨p + 1, hp⟩ = .neg)) ∧
  (∀ p (hp : p < 2 * k' + 3), p % 2 = 1 → y.prefixHeight p = 0 → y.val ⟨p, hp⟩ = .pos) ∧
  (∀ p (hp2 : p + 2 < 2 * k' + 3), p % 2 = 0 → y.prefixHeight p = 0 →
    ¬ (y.val ⟨p, by omega⟩ = .pos ∧ y.val ⟨p + 1, by omega⟩ = .zero ∧ y.val ⟨p + 2, hp2⟩ = .pos)) ∧
  ¬ (y.endHeight = 0 ∧ y.val ⟨2 * k', by omega⟩ = .neg ∧
      y.val ⟨2 * k' + 1, by omega⟩ = .zero ∧ y.val ⟨2 * k' + 2, by omega⟩ = .neg)

/-- **Phase 4 Theorem 4 (Explicit Characterization)**:
A UM-word of size `k ≥ 2` is admissible and event-free iff it satisfies all five clauses of `SatisfiesCond14`. -/
theorem eventFree_iff_conditions {k' : ℕ} (y : StepWord (2 * k' + 3)) :
    (y.Admissible ∧ y.EventFree) ↔ y.SatisfiesCond14 := by
  constructor
  · rintro ⟨hadm, hef⟩
    have hnn := prefixHeight_nonneg_of_eventFree y hadm hef
    refine ⟨hnn, ?_, ?_, ?_, ?_⟩
    · intro p hp ⟨h0, h1⟩
      exact (hadm p hp).1 ⟨h0, h1, hnn p (by omega)⟩
    · intro p hp hpodd hH
      cases hv : y.val ⟨p, hp⟩ with
      | pos => rfl
      | zero => exact absurd (Or.inl ⟨hp, hpodd, hH, Or.inl hv⟩) (hef p hp)
      | neg => exact absurd (Or.inl ⟨hp, hpodd, hH, Or.inr hv⟩) (hef p hp)
    · intro p hp2 hpev hH htrip
      exact hef p (by omega) (Or.inr (Or.inr (Or.inl ⟨hp2, hpev, hH, Or.inr htrip⟩)))
    · rintro ⟨hend, h0, h1, h2⟩
      have hH_mid : y.prefixHeight (2 * k' + 1) = 1 := by
        have hs1 : y.endHeight = y.prefixHeight (2 * k' + 2) + (y.val ⟨2 * k' + 2, by omega⟩).toInt :=
          y.prefixHeight_succ (r := 2 * k' + 2) (by omega)
        have hs0 : y.prefixHeight (2 * k' + 2) =
            y.prefixHeight (2 * k' + 1) + (y.val ⟨2 * k' + 1, by omega⟩).toInt :=
          y.prefixHeight_succ (r := 2 * k' + 1) (by omega)
        rw [hs0, h1, h2, hend] at hs1
        simp only [Tri.toInt] at hs1
        omega
      exact hef (2 * k' + 1) (by omega)
        (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, hH_mid, h0, h2, Or.inr h1⟩)))
  · rintro ⟨hnn, hnopeak, hM0, hnoT, hnoT'⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      constructor
      · rintro ⟨h0, h1, _⟩; exact hnopeak p hp ⟨h0, h1⟩
      · rintro ⟨_, _, hle⟩; have := hnn p (by omega); omega
    · intro p hp hev
      rcases hev with ⟨hp', hpodd, hH, hval⟩ | ⟨_, _, hH, _⟩ |
        ⟨hp2, hpev, hH, ⟨h0, _, _⟩ | hpos⟩ | ⟨_, hp_eq, _, hH, hprev, hlast, hmid⟩
      · have hpos := hM0 p hp' hpodd hH
        rcases hval with h | h <;> (rw [hpos] at h; cases h)
      · have := hnn p (by omega); omega
      · have hneg1 : y.prefixHeight (p + 1) = -1 := by
          rw [y.prefixHeight_succ (by omega), hH, h0]; decide
        have := hnn (p + 1) (by omega); omega
      · exact hnoT p hp2 hpev hH hpos
      · rcases hmid with hneg | hzero
        · have hend : y.prefixHeight (2 * k' + 3) = -1 := by
            rw [y.prefixHeight_succ (r := 2 * k' + 2) (by omega),
                y.prefixHeight_succ (r := 2 * k' + 1) (by omega)]
            have hHp : y.prefixHeight (2 * k' + 1) = 1 := by simpa [hp_eq] using hH
            have hneg' : y.val ⟨2 * k' + 1, by omega⟩ = .neg := by simpa using hneg
            have hlast' : y.val ⟨2 * k' + 2, by omega⟩ = .neg := by simpa using hlast
            rw [hHp, hneg', hlast']; decide
          have := hnn (2 * k' + 3) le_rfl; omega
        · have hend : y.endHeight = 0 := by
            unfold StepWord.endHeight
            rw [y.prefixHeight_succ (r := 2 * k' + 2) (by omega),
                y.prefixHeight_succ (r := 2 * k' + 1) (by omega)]
            have hHp : y.prefixHeight (2 * k' + 1) = 1 := by simpa [hp_eq] using hH
            have hzero' : y.val ⟨2 * k' + 1, by omega⟩ = .zero := by simpa using hzero
            have hlast' : y.val ⟨2 * k' + 2, by omega⟩ = .neg := by simpa using hlast
            rw [hHp, hzero', hlast']; decide
          exact hnoT' ⟨hend, hprev, hzero, hlast⟩

/-- The full reflection involution `phi` on `StepWord (2 * k' + 3)` (acting at the least event). -/
def phi {k' : ℕ} (y : StepWord (2 * k' + 3)) : StepWord (2 * k' + 3) :=
  if h : y.events.Nonempty then phiAt y (y.events.min' h) else y

private theorem phi_props {k' : ℕ} (y : StepWord (2 * k' + 3)) (hadm : y.Admissible)
    (h : y.events.Nonempty) :
    (phi y).Admissible ∧
    (phi y).events.Nonempty ∧
    (phi y).endHeight = -1 - y.endHeight ∧
    phi (phi y) = y := by
  let p := y.events.min' h
  have hp_mem := Finset.min'_mem y.events h
  have hp_lt : p < 2 * k' + 3 := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1
  have hp_ev : HasEvent y p := (Finset.mem_filter.mp hp_mem).2
  have hleast : ∀ q < p, ¬ HasEvent y q := fun q hq hevq => by
    have hm : q ∈ y.events := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hevq⟩
    have := Finset.min'_le y.events q hm
    omega
  have hphi_eq : phi y = phiAt y p := by simp only [phi, h, ↓reduceDIte]; rfl
  have ⟨hzev, hno_earlier, hinvol⟩ := phiAt_least_event_and_invol y p hp_ev hleast
  have hp_mem' : p ∈ (phi y).events := by
    rw [hphi_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hzev⟩
  have hne' : (phi y).events.Nonempty := ⟨p, hp_mem'⟩
  have hmin_eq : (phi y).events.min' hne' = p := by
    refine le_antisymm (Finset.min'_le _ p hp_mem') (Finset.le_min' _ _ _ fun q hq => ?_)
    by_contra hlt
    have hq_ev : HasEvent (phiAt y p) q := by rw [← hphi_eq]; exact (Finset.mem_filter.mp hq).2
    exact hno_earlier q (by omega) hq_ev
  refine ⟨?_, hne', ?_, ?_⟩
  · rw [hphi_eq]; exact phiAt_admissible y hadm p hp_ev
  · rw [hphi_eq]; exact (phiAt_heights_mirror y p hp_ev).1
  · have hstep : phi (phi y) = phiAt (phi y) ((phi y).events.min' hne') := by
      change (if h : (phi y).events.Nonempty then phiAt (phi y) ((phi y).events.min' h) else phi y) = _
      simp only [hne', ↓reduceDIte]
    rw [hstep, hmin_eq, hphi_eq, hinvol]

/-- Multiplicity `f_{k, j}`: number of event-free admissible UM-words of size `k` ending at `j`. -/
def eventFreeCount (k j : ℕ) : ℕ :=
  ((Finset.univ : Finset (UMWord k)).filter fun y =>
    y.Admissible ∧ y.EventFree ∧ y.endHeight = (j : ℤ)).card

/-- **Phase 4 Theorem 4 (Exact Coefficient Difference Identity)**:
For every `k ≥ 2` and `j : ℕ`, `(D k).coeff j - (D k).coeff (j + 1) = f_{k, j}`. -/
theorem D_diff_eq_eventFree {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    (D k).coeff (j : ℤ) - (D k).coeff ((j + 1 : ℕ) : ℤ) = (eventFreeCount k j : ℤ) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have hsym := D_symm (k' + 2) ((j + 1 : ℕ) : ℤ)
  rw [← hsym]
  have hneg : -((j + 1 : ℕ) : ℤ) = -1 - (j : ℤ) := by omega
  rw [hneg, D_eq_admissible_umwords (by omega)]
  have hlen : 2 * (k' + 2) - 1 = 2 * k' + 3 := by omega
  -- Work directly at length `2 * k' + 3` using `cast`/equality
  have hDcoeff : ∀ s : ℤ,
      (∑ y ∈ (Finset.univ : Finset (StepWord (2 * k' + 3))).filter StepWord.Admissible,
        qPow y.endHeight).coeff s =
      (((Finset.univ : Finset (StepWord (2 * k' + 3))).filter fun y =>
        y.Admissible ∧ y.endHeight = s).card : ℤ) := by
    intro s
    rw [coeff_sum_LPoly]
    have hcongr : ∀ y : StepWord (2 * k' + 3),
        (qPow y.endHeight).coeff s = if y.endHeight = s then 1 else 0 :=
      fun y => coeff_qPow y.endHeight s
    rw [Finset.sum_congr rfl fun y _ => hcongr y, Finset.card_filter, Finset.sum_filter]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> tauto
  -- Transport across `hlen`
  have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂),
      (∑ y ∈ (Finset.univ : Finset (StepWord m₁)).filter StepWord.Admissible,
          qPow y.endHeight).coeff (j : ℤ) -
        (∑ y ∈ (Finset.univ : Finset (StepWord m₁)).filter StepWord.Admissible,
          qPow y.endHeight).coeff (-1 - (j : ℤ)) =
      (((Finset.univ : Finset (StepWord m₁)).filter fun y =>
          y.Admissible ∧ y.EventFree ∧ y.endHeight = (j : ℤ)).card : ℤ) ↔
      (∑ y ∈ (Finset.univ : Finset (StepWord m₂)).filter StepWord.Admissible,
          qPow y.endHeight).coeff (j : ℤ) -
        (∑ y ∈ (Finset.univ : Finset (StepWord m₂)).filter StepWord.Admissible,
          qPow y.endHeight).coeff (-1 - (j : ℤ)) =
      (((Finset.univ : Finset (StepWord m₂)).filter fun y =>
          y.Admissible ∧ y.EventFree ∧ y.endHeight = (j : ℤ)).card : ℤ) := by
    rintro m₁ _ rfl; exact Iff.rfl
  unfold eventFreeCount UMWord
  rw [hcast (2 * (k' + 2) - 1) (2 * k' + 3) hlen, hDcoeff (j : ℤ), hDcoeff (-1 - (j : ℤ))]
  let Ppos := (Finset.univ : Finset (StepWord (2 * k' + 3))).filter fun y =>
    y.Admissible ∧ y.endHeight = (j : ℤ)
  let PposEv := (Finset.univ : Finset (StepWord (2 * k' + 3))).filter fun y =>
    y.Admissible ∧ y.events.Nonempty ∧ y.endHeight = (j : ℤ)
  let PposFree := (Finset.univ : Finset (StepWord (2 * k' + 3))).filter fun y =>
    y.Admissible ∧ y.EventFree ∧ y.endHeight = (j : ℤ)
  let Pneg := (Finset.univ : Finset (StepWord (2 * k' + 3))).filter fun y =>
    y.Admissible ∧ y.endHeight = -1 - (j : ℤ)
  have hdisj : Disjoint PposFree PposEv := by
    rw [Finset.disjoint_left]; intro y h1 h2
    have hf := (Finset.mem_filter.mp h1).2.2.1
    have he := (Finset.mem_filter.mp h2).2.2.1
    rw [y.eventFree_iff_events_empty.mp hf] at he
    exact Finset.not_nonempty_empty he
  have hunion : Ppos = PposFree ∪ PposEv := by
    ext y
    simp only [Ppos, PposFree, PposEv, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, y.eventFree_iff_events_empty, Finset.nonempty_iff_ne_empty]
    tauto
  have hcard_split : Ppos.card = PposFree.card + PposEv.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  -- Bijection `phi : PposEv ≃ Pneg` (every word in `Pneg` has negative end height so has an event!)
  have hcard_bij : PposEv.card = Pneg.card := by
    refine Finset.card_bij (fun y _ => phi y) ?_ ?_ ?_
    · intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨hadm, hne, hend⟩
      have ⟨hadm', _, hend', _⟩ := phi_props y hadm hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadm', by omega⟩
    · intro y₁ hy₁ y₂ hy₂ hEq
      rcases (Finset.mem_filter.mp hy₁).2 with ⟨hadm₁, hne₁, _⟩
      rcases (Finset.mem_filter.mp hy₂).2 with ⟨hadm₂, hne₂, _⟩
      have h1 := (phi_props y₁ hadm₁ hne₁).2.2.2
      have h2 := (phi_props y₂ hadm₂ hne₂).2.2.2
      rw [← h1, ← h2, hEq]
    · intro z hz
      rcases (Finset.mem_filter.mp hz).2 with ⟨hadm_z, hend_z⟩
      have hne_z : z.events.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hnn := prefixHeight_nonneg_of_eventFree z hadm_z (z.eventFree_iff_events_empty.mpr hemp)
          (2 * k' + 3) le_rfl
        change 0 ≤ z.endHeight at hnn
        omega
      have ⟨hadm_y, hne_y, hend_y, hinv⟩ := phi_props z hadm_z hne_z
      refine ⟨phi z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadm_y, hne_y, by omega⟩, hinv⟩
  change (Ppos.card : ℤ) - (Pneg.card : ℤ) = (PposFree.card : ℤ)
  omega

/-- Every step word of length `m` has `|endHeight y| ≤ m`. -/
private theorem abs_endHeight_le {m : ℕ} (y : StepWord m) : |y.endHeight| ≤ (m : ℤ) := by
  unfold StepWord.endHeight StepWord.prefixHeight
  have h1 : |∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < m), (y.val i).toInt| ≤
      ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < m), |(y.val i).toInt| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < m), |(y.val i).toInt| ≤
      ∑ _i ∈ (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < m), (1 : ℤ) :=
    Finset.sum_le_sum fun i _ => by cases y.val i <;> decide
  have hfilt : (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < m) = Finset.univ := by
    ext i; simp
  rw [hfilt] at h1 h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
  rw [hfilt]
  omega

theorem D_coeff_eq_zero_of_abs_ge {k : ℕ} (hk : 1 ≤ k) {s : ℤ} (hs : (2 * k : ℤ) ≤ |s|) :
    (D k).coeff s = 0 := by
  rw [D_eq_admissible_umwords hk, coeff_sum_LPoly]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [coeff_qPow]
  have hle := abs_endHeight_le y
  have hne : y.endHeight ≠ s := by
    rw [abs_le] at hle
    rcases le_or_gt 0 s with h | h
    · rw [abs_of_nonneg h] at hs; omega
    · rw [abs_of_neg h] at hs; omega
  simp [hne]

/-- **Phase 4 Theorem 4 (Block Decomposition of `D_k`)**:
For every `k ≥ 2`, `D k = ∑ j ∈ Finset.range (2 * k), f_{k, j} * [2j + 1]`. -/
theorem D_block_decomp {k : ℕ} (hk : 2 ≤ k) :
    D k = ∑ j ∈ Finset.range (2 * k), (eventFreeCount k j : LPoly) * blockPoly j :=
  blockDecomp_of_symm_diff (D_symm k)
    (fun s hs => D_coeff_eq_zero_of_abs_ge (by omega) (by simpa using hs))
    (fun j _ => D_diff_eq_eventFree hk j)

/-! ## Theorem 5: Rank-Symmetry & Rank-Unimodality of `3 × 2k` Rectangles for `k ≥ 1` -/

/-- For `k ≥ 1` and `j < 2k`, the multiplicity of the centered row of radius `j` in `S k` is `[j = 1] + ∑_{i = 2}^k f_{i, j}`. -/
def width3BlockMult (k j : ℕ) : ℕ :=
  (if j = 1 then 1 else 0) + ∑ i ∈ Finset.Icc 2 k, eventFreeCount i j

/-- **Phase 4 Theorem 5 (Exact Centred Odd-Width Block Decomposition of `S_k`)**:
For every `k ≥ 1`, `S k = ∑ j ∈ Finset.range (2 * k), F_{k, j} * [2j + 1]`. -/
theorem width3_block_decomp {k : ℕ} (hk : 1 ≤ k) :
    S k = ∑ j ∈ Finset.range (2 * k), (width3BlockMult k j : LPoly) * blockPoly j := by
  have hevent_zero : ∀ i j : ℕ, 1 ≤ i → 2 * i ≤ j → eventFreeCount i j = 0 := by
    intro i j hi hij
    unfold eventFreeCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ ⟨_, _, hend⟩
    have hle := abs_endHeight_le y
    rw [hend, abs_of_nonneg (Int.natCast_nonneg j)] at hle
    omega
  induction k, hk using Nat.le_induction with
  | base =>
    rw [S_one]
    have hrange : Finset.range 2 = {0, 1} := by decide
    rw [hrange, Finset.sum_pair (by decide)]
    simp [width3BlockMult]
  | succ k hk ih =>
    have hstep : S (k + 1) = S k + D (k + 1) := by simp [D]
    rw [hstep, ih, D_block_decomp (by omega : 2 ≤ k + 1)]
    have hSk_ext : ∑ j ∈ Finset.range (2 * k), (width3BlockMult k j : LPoly) * blockPoly j =
        ∑ j ∈ Finset.range (2 * (k + 1)), (width3BlockMult k j : LPoly) * blockPoly j := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => ?_
      have hjge : 2 * k ≤ j := by rw [Finset.mem_range] at hnot; omega
      have hzero : width3BlockMult k j = 0 := by
        unfold width3BlockMult
        have h1 : j ≠ 1 := by omega
        have h2 : ∑ i ∈ Finset.Icc 2 k, eventFreeCount i j = 0 :=
          Finset.sum_eq_zero fun i hi => hevent_zero i j (by
            have := (Finset.mem_Icc.mp hi).1; omega) (by
            have := (Finset.mem_Icc.mp hi).2; omega)
        simp [h1, h2]
      simp [hzero]
    rw [hSk_ext, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmult : width3BlockMult (k + 1) j = width3BlockMult k j + eventFreeCount (k + 1) j := by
      unfold width3BlockMult
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 2 k := by simp
      rw [hIcc, Finset.sum_insert hnot]
      omega
    rw [hmult]
    push_cast
    ring

/-- **Main Theorem (Width-3 Rank-Symmetry & Rank-Unimodality, Pointwise Form)**:
For every `k ≥ 1`, the flip-rank counts `r_0, ..., r_{4k - 2}` of `rectBoard 3 (2 * k)` satisfy:
- Symmetry: `r_i = r_{4k - 2 - i}` for all `i ≤ 4k - 2`,
- Unimodality: rising on `0 .. 2k - 1` and falling on `2k - 1 .. 4k - 2`. -/
theorem width3_rank_symm_and_unimodal {k : ℕ} (hk : 1 ≤ k) :
    (∀ i ≤ 4 * k - 2,
      tilingRankCount (rectBoard 3 (2 * k)) i =
        tilingRankCount (rectBoard 3 (2 * k)) (4 * k - 2 - i)) ∧
    (∀ i j, i ≤ j → j ≤ 2 * k - 1 →
      tilingRankCount (rectBoard 3 (2 * k)) i ≤ tilingRankCount (rectBoard 3 (2 * k)) j) ∧
    (∀ i j, 2 * k - 1 ≤ i → i ≤ j → j ≤ 4 * k - 2 →
      tilingRankCount (rectBoard 3 (2 * k)) j ≤ tilingRankCount (rectBoard 3 (2 * k)) i) := by
  have ⟨hsym, _, hdec⟩ := symm_and_unimodal_of_blockDecomp (width3_block_decomp hk)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have h1 := tilingRankCount_width3_eq_S_coeff hk i
    have h2 := tilingRankCount_width3_eq_S_coeff hk (4 * k - 2 - i)
    have harg : ((4 * k - 2 - i : ℕ) : ℤ) - ((2 * k - 1 : ℕ) : ℤ) =
        -(((i : ℤ) - ((2 * k - 1 : ℕ) : ℤ))) := by omega
    rw [harg, hsym] at h2
    omega
  · intro i j hij hj
    have h1 := tilingRankCount_width3_eq_S_coeff hk i
    have h2 := tilingRankCount_width3_eq_S_coeff hk j
    have ha : (i : ℤ) - ((2 * k - 1 : ℕ) : ℤ) = -(((2 * k - 1 - i : ℕ) : ℤ)) := by omega
    have hb : (j : ℤ) - ((2 * k - 1 : ℕ) : ℤ) = -(((2 * k - 1 - j : ℕ) : ℤ)) := by omega
    rw [ha, hsym] at h1
    rw [hb, hsym] at h2
    have hle := hdec (2 * k - 1 - j) (2 * k - 1 - i) (by omega)
    omega
  · intro i j hi hij hj
    have h1 := tilingRankCount_width3_eq_S_coeff hk i
    have h2 := tilingRankCount_width3_eq_S_coeff hk j
    have ha : (i : ℤ) - ((2 * k - 1 : ℕ) : ℤ) = ((i - (2 * k - 1) : ℕ) : ℤ) := by omega
    have hb : (j : ℤ) - ((2 * k - 1 : ℕ) : ℤ) = ((j - (2 * k - 1) : ℕ) : ℤ) := by omega
    rw [ha] at h1
    rw [hb] at h2
    have hle := hdec (i - (2 * k - 1)) (j - (2 * k - 1)) (by omega)
    omega

/-- **Main Theorem (Phase 4 Theorem 5, List Symmetry)**:
For every `k ≥ 1`, `rankCountList (rectBoard 3 (2 * k)) (4 * k - 2)` is symmetric. -/
theorem width3_rank_symmetric {k : ℕ} (hk : 1 ≤ k) :
    IsSymmetric (rankCountList (rectBoard 3 (2 * k)) (4 * k - 2)) := by
  unfold IsSymmetric rankCountList
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_ofFn] at h2
    rw [List.getElem_reverse]
    simp only [List.length_ofFn, List.getElem_ofFn]
    exact ((width3_rank_symm_and_unimodal hk).1 i (by omega)).symm

/-- **Main Theorem (Phase 4 Theorem 5, Unconditional Rank-Unimodality for All `3 × 2k`)**:
For every `k ≥ 1`, the flip-rank sequence `rankCountList (rectBoard 3 (2 * k)) (4 * k - 2)`
of the `3 × 2k` rectangle is unimodal. -/
theorem width3_rank_unimodal {k : ℕ} (hk : 1 ≤ k) :
    IsUnimodal (rankCountList (rectBoard 3 (2 * k)) (4 * k - 2)) := by
  have ⟨_, hup, hdn⟩ := width3_rank_symm_and_unimodal hk
  refine ⟨2 * k - 1, ?_, ?_⟩
  · intro i j hj hij hjm
    simp only [rankCountList, List.length_ofFn] at hj
    simp only [rankCountList, List.getElem_ofFn]
    exact hup i j hij hjm
  · intro i j hj hij hmi
    simp only [rankCountList, List.length_ofFn] at hj
    simp only [rankCountList, List.getElem_ofFn]
    exact hdn i j hmi hij (by omega)

/-- **Main Theorem (Width-3 Satisfies `DominoUnimodalityConjecture` Unconditionally)**:
Every `3 × n` rectangle with `Even (3 * n)` and `n ≥ 1` has a unimodal rank sequence. -/
theorem width3_conjecture_holds (n : ℕ) (hn : 1 ≤ n) (heven : Even (3 * n)) :
    ∃ M : ℕ, (∀ r > M, tilingRankCount (rectBoard 3 n) r = 0) ∧
      IsUnimodal (rankCountList (rectBoard 3 n) M) := by
  have hn_even : Even n := by
    rcases heven with ⟨t, ht⟩
    refine ⟨n / 2, ?_⟩; omega
  rcases hn_even with ⟨k, rfl⟩
  have h2k : k + k = 2 * k := by omega
  rw [h2k] at hn ⊢
  have hk : 1 ≤ k := by omega
  exact ⟨4 * k - 2, fun r hr => tilingRankCount_width3_eq_zero_of_gt hk hr,
    width3_rank_unimodal hk⟩

/-- **Transposed Width-3 (`2k × 3`)**: Every `2k × 3` rectangle (`k ≥ 1`) is also
rank-symmetric and rank-unimodal with the exact same rank counts. -/
theorem width3_transposed_rank_symmetric {k : ℕ} (hk : 1 ≤ k) :
    IsSymmetric (rankCountList (rectBoard (2 * k) 3) (4 * k - 2)) := by
  have heq : rankCountList (rectBoard (2 * k) 3) (4 * k - 2) =
      rankCountList (rectBoard 3 (2 * k)) (4 * k - 2) := by
    unfold rankCountList
    apply List.ext_getElem <;> simp only [List.length_ofFn, List.getElem_ofFn]
    intro i hi _
    exact (tilingRankCount_width3_transpose hk (by omega)).trans
      ((width3_rank_symm_and_unimodal hk).1 i (by omega)).symm
  rw [heq]
  exact width3_rank_symmetric hk

theorem width3_transposed_rank_unimodal {k : ℕ} (hk : 1 ≤ k) :
    IsUnimodal (rankCountList (rectBoard (2 * k) 3) (4 * k - 2)) := by
  have heq : rankCountList (rectBoard (2 * k) 3) (4 * k - 2) =
      rankCountList (rectBoard 3 (2 * k)) (4 * k - 2) := by
    unfold rankCountList
    apply List.ext_getElem <;> simp only [List.length_ofFn, List.getElem_ofFn]
    intro i hi _
    exact (tilingRankCount_width3_transpose hk (by omega)).trans
      ((width3_rank_symm_and_unimodal hk).1 i (by omega)).symm
  rw [heq]
  exact width3_rank_unimodal hk

/-! ## Checker's Addition A1: Strict Positivity of `f_{k, j}` for `k = 4` and `k ≥ 6` -/

/-- Append `(.pos, .pos)` to a `StepWord (2 * k' + 3)` to get a `StepWord (2 * (k' + 1) + 3)`. -/
def appendPosPos {k' : ℕ} (y : StepWord (2 * k' + 3)) : StepWord (2 * (k' + 1) + 3) where
  val := fun i => if h : i.val < 2 * k' + 3 then y.val ⟨i.val, h⟩ else .pos
  even_nonzero := by
    intro i hi
    by_cases h : i.val < 2 * k' + 3
    · simp only [h, ↓reduceDIte]; exact y.even_nonzero ⟨i.val, h⟩ hi
    · simp only [h, ↓reduceDIte]; decide

private theorem prefixHeight_appendPosPos {k' : ℕ} (y : StepWord (2 * k' + 3)) :
    (∀ r ≤ 2 * k' + 3, (appendPosPos y).prefixHeight r = y.prefixHeight r) ∧
    (appendPosPos y).prefixHeight (2 * k' + 4) = y.endHeight + 1 ∧
    (appendPosPos y).endHeight = y.endHeight + 2 := by
  have hpre : ∀ r ≤ 2 * k' + 3, (appendPosPos y).prefixHeight r = y.prefixHeight r := by
    intro r hr
    unfold StepWord.prefixHeight
    refine Finset.sum_bij (fun i hi => ⟨i.val, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      exact ⟨⟨j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩
    · intro i hi
      have hilt : i.val < 2 * k' + 3 := by have := (Finset.mem_filter.mp hi).2; omega
      simp [appendPosPos, hilt]
  have h4 : (appendPosPos y).prefixHeight (2 * k' + 4) = y.endHeight + 1 := by
    rw [(appendPosPos y).prefixHeight_succ (r := 2 * k' + 3) (by omega), hpre (2 * k' + 3) le_rfl]
    simp [appendPosPos, StepWord.endHeight, Tri.toInt]
  have h5 : (appendPosPos y).endHeight = y.endHeight + 2 := by
    have heq : (appendPosPos y).endHeight = (appendPosPos y).prefixHeight ((2 * k' + 4) + 1) := rfl
    rw [heq, (appendPosPos y).prefixHeight_succ (r := 2 * k' + 4) (by omega), h4]
    simp [appendPosPos, Tri.toInt]; ring
  exact ⟨hpre, h4, h5⟩

private theorem satisfiesCond14_appendPosPos {k' : ℕ} {y : StepWord (2 * k' + 3)}
    (hy : y.SatisfiesCond14) : (appendPosPos y).SatisfiesCond14 := by
  rcases hy with ⟨hnn, hnopeak, hM0, hnoT, _⟩
  have ⟨hpre, h4, h5⟩ := prefixHeight_appendPosPos y
  have hyend : 0 ≤ y.endHeight := hnn (2 * k' + 3) le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    by_cases hr1 : r ≤ 2 * k' + 3
    · rw [hpre r hr1]; exact hnn r hr1
    · by_cases hr2 : r = 2 * k' + 4
      · rw [hr2, h4]; omega
      · have hr3 : r = 2 * (k' + 1) + 3 := by omega
        rw [hr3]; change 0 ≤ (appendPosPos y).endHeight; rw [h5]; omega
  · intro p hp ⟨h0, h1⟩
    by_cases hp1 : p + 1 < 2 * k' + 3
    · simp only [appendPosPos, show p < 2 * k' + 3 by omega, hp1, ↓reduceDIte] at h0 h1
      exact hnopeak p hp1 ⟨h0, h1⟩
    · simp only [appendPosPos, hp1, ↓reduceDIte] at h1; cases h1
  · intro p hp hpodd hH
    by_cases hp1 : p < 2 * k' + 3
    · rw [hpre p (by omega)] at hH
      simp only [appendPosPos, hp1, ↓reduceDIte]
      exact hM0 p hp1 hpodd hH
    · simp only [appendPosPos, hp1, ↓reduceDIte]
  · intro p hp2 hpev hH ⟨h0, h1, h2⟩
    by_cases hp1 : p + 2 < 2 * k' + 3
    · rw [hpre p (by omega)] at hH
      simp only [appendPosPos, show p < 2 * k' + 3 by omega,
        show p + 1 < 2 * k' + 3 by omega, hp1, ↓reduceDIte] at h0 h1 h2
      exact hnoT p hp1 hpev hH ⟨h0, h1, h2⟩
    · have hp_eq : p = 2 * k' + 2 := by omega
      simp only [appendPosPos, show ¬ (p + 1 < 2 * k' + 3) by omega, ↓reduceDIte] at h1
      cases h1
  · rintro ⟨_, _, _, hlast⟩
    simp only [appendPosPos, show ¬ (2 * (k' + 1) + 2 < 2 * k' + 3) by omega, ↓reduceDIte] at hlast
    cases hlast

/-- Helper: existence of a `StepWord (2 * k' + 3)` satisfying all five clauses of `SatisfiesCond14` and ending at `j`
implies `0 < eventFreeCount (k' + 2) j`. -/
private theorem eventFreeCount_pos_of_witness {k' j : ℕ}
    (y : StepWord (2 * k' + 3)) (hcond : y.SatisfiesCond14) (hend : y.endHeight = (j : ℤ)) :
    0 < eventFreeCount (k' + 2) j := by
  have ⟨hadm, hef⟩ := (eventFree_iff_conditions y).mpr hcond
  have hcast : ∀ (n m : ℕ) (h : n = m),
      ((Finset.univ : Finset (StepWord n)).filter fun w =>
        w.Admissible ∧ w.EventFree ∧ w.endHeight = (j : ℤ)).card =
      ((Finset.univ : Finset (StepWord m)).filter fun w =>
        w.Admissible ∧ w.EventFree ∧ w.endHeight = (j : ℤ)).card := by
    rintro n _ rfl; rfl
  unfold eventFreeCount UMWord
  rw [hcast (2 * (k' + 2) - 1) (2 * k' + 3) (by omega)]
  exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadm, hef, hend⟩⟩

/-- **Step Inequality (`f_{k+1, j+2} ≥ f_{k, j}`)** for all `k ≥ 2`: appending `(+1, +1)` injects
admissible event-free words of size `k` ending at `j` into those of size `k + 1` ending at `j + 2`. -/
theorem eventFreeCount_le_succ {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    eventFreeCount k j ≤ eventFreeCount (k + 1) (j + 2) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have hcast : ∀ (n m : ℕ) (h : n = m),
      ((Finset.univ : Finset (StepWord n)).filter fun y =>
        y.Admissible ∧ y.EventFree ∧ y.endHeight = (j : ℤ)).card =
      ((Finset.univ : Finset (StepWord m)).filter fun y =>
        y.Admissible ∧ y.EventFree ∧ y.endHeight = (j : ℤ)).card := by
    rintro n _ rfl; rfl
  have hcast2 : ∀ (n m : ℕ) (h : n = m),
      ((Finset.univ : Finset (StepWord n)).filter fun y =>
        y.Admissible ∧ y.EventFree ∧ y.endHeight = ((j + 2 : ℕ) : ℤ)).card =
      ((Finset.univ : Finset (StepWord m)).filter fun y =>
        y.Admissible ∧ y.EventFree ∧ y.endHeight = ((j + 2 : ℕ) : ℤ)).card := by
    rintro n _ rfl; rfl
  unfold eventFreeCount UMWord
  rw [hcast (2 * (k' + 2) - 1) (2 * k' + 3) (by omega),
      hcast2 (2 * (k' + 2 + 1) - 1) (2 * (k' + 1) + 3) (by omega)]
  refine Finset.card_le_card_of_injOn appendPosPos ?_ ?_
  · intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨hadm, hef, hend⟩
    have hcond := (eventFree_iff_conditions y).mp ⟨hadm, hef⟩
    have ⟨hadm', hef'⟩ := (eventFree_iff_conditions (appendPosPos y)).mpr
      (satisfiesCond14_appendPosPos hcond)
    have hend' : (appendPosPos y).endHeight = ((j + 2 : ℕ) : ℤ) := by
      rw [(prefixHeight_appendPosPos y).2.2, hend]; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadm', hef', hend'⟩
  · intro y₁ _ y₂ _ hEq
    ext i
    have h := congrArg (fun w : StepWord (2 * (k' + 1) + 3) => w.val ⟨i.val, by omega⟩) hEq
    simpa [appendPosPos, i.isLt] using h

/-- Construct a `StepWord` from an explicit list of `Tri`s of the right length. -/
private def wordOfList {m : ℕ} (l : List Tri) (hl : l.length = m)
    (heven : ∀ p : Fin m, p.val % 2 = 0 → l[p.val]'(by omega) ≠ .zero) : StepWord m where
  val := fun p => l[p.val]'(by omega)
  even_nonzero := heven

/-- Helper: verify the five clauses of `SatisfiesCond14` on explicit words using finite quantifiers. -/
private theorem satisfiesCond14_of_decide {k' : ℕ} (y : StepWord (2 * k' + 3))
    (h1 : ∀ r : Fin (2 * k' + 4), 0 ≤ y.prefixHeight r.val)
    (h2 : ∀ p : Fin (2 * k' + 2), ¬ (y.val ⟨p.val, by omega⟩ = .pos ∧ y.val ⟨p.val + 1, by omega⟩ = .neg))
    (h3 : ∀ p : Fin (2 * k' + 3), p.val % 2 = 1 → y.prefixHeight p.val = 0 → y.val p = .pos)
    (h4 : ∀ p : Fin (2 * k' + 1), p.val % 2 = 0 → y.prefixHeight p.val = 0 →
      ¬ (y.val ⟨p.val, by omega⟩ = .pos ∧ y.val ⟨p.val + 1, by omega⟩ = .zero ∧
          y.val ⟨p.val + 2, by omega⟩ = .pos))
    (h5 : ¬ (y.endHeight = 0 ∧ y.val ⟨2 * k', by omega⟩ = .neg ∧
      y.val ⟨2 * k' + 1, by omega⟩ = .zero ∧ y.val ⟨2 * k' + 2, by omega⟩ = .neg)) :
    y.SatisfiesCond14 :=
  ⟨fun r hr => h1 ⟨r, by omega⟩,
   fun p hp => h2 ⟨p, by omega⟩,
   fun p hp => h3 ⟨p, hp⟩,
   fun p hp2 => h4 ⟨p, by omega⟩,
   h5⟩

private theorem eventFreeCount_4_pos (j : ℕ) (hj : j < 8) : 0 < eventFreeCount 4 j := by
  have check : ∀ (l : List Tri) (hl : l.length = 7)
      (he : ∀ p : Fin 7, p.val % 2 = 0 → l[p.val]'(by omega) ≠ .zero),
      let y : StepWord (2 * 2 + 3) := wordOfList l hl he
      (∀ r : Fin 8, 0 ≤ y.prefixHeight r.val) →
      (∀ p : Fin 6, ¬ (y.val ⟨p.val, by omega⟩ = .pos ∧ y.val ⟨p.val + 1, by omega⟩ = .neg)) →
      (∀ p : Fin 7, p.val % 2 = 1 → y.prefixHeight p.val = 0 → y.val p = .pos) →
      (∀ p : Fin 5, p.val % 2 = 0 → y.prefixHeight p.val = 0 →
        ¬ (y.val ⟨p.val, by omega⟩ = .pos ∧ y.val ⟨p.val + 1, by omega⟩ = .zero ∧
            y.val ⟨p.val + 2, by omega⟩ = .pos)) →
      ¬ (y.endHeight = 0 ∧ y.val ⟨4, by omega⟩ = .neg ∧
        y.val ⟨5, by omega⟩ = .zero ∧ y.val ⟨6, by omega⟩ = .neg) →
      y.endHeight = (j : ℤ) →
      0 < eventFreeCount 4 j :=
    fun l hl he h1 h2 h3 h4 h5 hend =>
      eventFreeCount_pos_of_witness (k' := 2) (wordOfList l hl he)
        (satisfiesCond14_of_decide _ h1 h2 h3 h4 h5) hend
  interval_cases j
  · exact check [.pos, .pos, .pos, .zero, .neg, .neg, .neg] rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact check [.pos, .pos, .pos, .zero, .neg, .zero, .neg] rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact check [.pos, .pos, .pos, .zero, .neg, .neg, .pos] rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact check [.pos, .pos, .pos, .zero, .pos, .zero, .neg] rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact check [.pos, .pos, .pos, .pos, .pos, .zero, .neg] rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact check [.pos, .pos, .pos, .zero, .pos, .zero, .pos] rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact check [.pos, .pos, .pos, .zero, .pos, .pos, .pos] rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact check [.pos, .pos, .pos, .pos, .pos, .pos, .pos] rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem eventFreeCount_6_2_pos : 0 < eventFreeCount 6 2 := by
  let y : StepWord (2 * 4 + 3) :=
    wordOfList [.pos, .pos, .pos, .pos, .pos, .zero, .neg, .zero, .neg, .zero, .neg] rfl (by decide)
  exact eventFreeCount_pos_of_witness (k' := 4) y
    (satisfiesCond14_of_decide y (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide)

/-- Helper: compute prefixHeight by induction from a closed-form function `h : ℕ → ℤ`. -/
private theorem prefixHeight_eq_of_steps {m : ℕ} (y : StepWord m) (h : ℕ → ℤ)
    (h0 : h 0 = 0)
    (hstep : ∀ r (hr : r < m), h (r + 1) = h r + (y.val ⟨r, hr⟩).toInt) :
    ∀ r ≤ m, y.prefixHeight r = h r := by
  intro r hr
  induction r with
  | zero => rw [y.prefixHeight_zero, h0]
  | succ r ih =>
    rw [y.prefixHeight_succ (by omega), ih (by omega), hstep r (by omega)]

/-- Explicit witness family for `j = 1` (`k ≥ 4`). -/
private theorem eventFreeCount_j1_pos {k : ℕ} (hk : 4 ≤ k) : 0 < eventFreeCount k 1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  by_cases hpar : (k' + 2) % 2 = 0
  · -- Even `k ≥ 4`: `1^(k-1), 0, -1, 0, (-1)^(k-3)`
    let y : StepWord (2 * k' + 3) :=
      { val := fun i =>
          if i.val < k' + 1 then .pos
          else if i.val = k' + 1 then .zero
          else if i.val = k' + 2 then .neg
          else if i.val = k' + 3 then .zero
          else .neg
        even_nonzero := by
          intro p hp
          split_ifs <;> first | decide | omega }
    let h : ℕ → ℤ := fun r =>
      if r ≤ k' + 1 then (r : ℤ)
      else if r = k' + 2 then (k' + 1 : ℤ)
      else if r = k' + 3 then (k' : ℤ)
      else if r = k' + 4 then (k' : ℤ)
      else (2 * k' + 4 : ℤ) - (r : ℤ)
    have hH : ∀ r ≤ 2 * k' + 3, y.prefixHeight r = h r :=
      prefixHeight_eq_of_steps y h (by simp [h]) fun r hr => by
        dsimp only [y, h]
        split_ifs <;> simp [Tri.toInt] <;> omega
    refine eventFreeCount_pos_of_witness y ⟨?_, ?_, ?_, ?_, ?_⟩ ?_
    · intro r hr; rw [hH r hr]; dsimp only [h]; split_ifs <;> omega
    · intro p hp ⟨h0, h1⟩; dsimp only [y] at h0 h1; split_ifs at h0 h1 <;> omega
    · intro p hp hpodd hHp
      rw [hH p (by omega)] at hHp; dsimp only [h] at hHp; split_ifs at hHp <;> omega
    · intro p hp2 _ hHp ⟨_, h1, _⟩
      rw [hH p (by omega)] at hHp; dsimp only [h] at hHp
      have hp0 : p = 0 := by split_ifs at hHp <;> omega
      subst hp0; dsimp only [y] at h1; simp [show 1 < k' + 1 by omega] at h1
    · rintro ⟨hend, _⟩
      unfold StepWord.endHeight at hend
      rw [hH (2 * k' + 3) le_rfl] at hend; dsimp only [h] at hend; split_ifs at hend <;> omega
    · unfold StepWord.endHeight
      rw [hH (2 * k' + 3) le_rfl]; dsimp only [h]; split_ifs <;> omega
  · -- Odd `k ≥ 5`: `1, 1, 1, 0, 1^(k-4), 0, (-1)^(k-2)`
    let y : StepWord (2 * k' + 3) :=
      { val := fun i =>
          if i.val < 3 then .pos
          else if i.val = 3 then .zero
          else if i.val < k' + 2 then .pos
          else if i.val = k' + 2 then .zero
          else .neg
        even_nonzero := by
          intro p hp
          split_ifs <;> first | decide | omega }
    let h : ℕ → ℤ := fun r =>
      if r ≤ 3 then (r : ℤ)
      else if r ≤ k' + 2 then (r : ℤ) - 1
      else if r = k' + 3 then (k' + 1 : ℤ)
      else (2 * k' + 4 : ℤ) - (r : ℤ)
    have hH : ∀ r ≤ 2 * k' + 3, y.prefixHeight r = h r :=
      prefixHeight_eq_of_steps y h (by simp [h]) fun r hr => by
        dsimp only [y, h]
        split_ifs <;> simp [Tri.toInt] <;> omega
    refine eventFreeCount_pos_of_witness y ⟨?_, ?_, ?_, ?_, ?_⟩ ?_
    · intro r hr; rw [hH r hr]; dsimp only [h]; split_ifs <;> omega
    · intro p hp ⟨h0, h1⟩; dsimp only [y] at h0 h1; split_ifs at h0 h1 <;> omega
    · intro p hp hpodd hHp
      rw [hH p (by omega)] at hHp; dsimp only [h] at hHp; split_ifs at hHp <;> omega
    · intro p hp2 _ hHp ⟨_, h1, _⟩
      rw [hH p (by omega)] at hHp; dsimp only [h] at hHp
      have hp0 : p = 0 := by split_ifs at hHp <;> omega
      subst hp0; dsimp only [y] at h1; simp at h1
    · rintro ⟨hend, _⟩
      unfold StepWord.endHeight at hend
      rw [hH (2 * k' + 3) le_rfl] at hend; dsimp only [h] at hend; split_ifs at hend <;> omega
    · unfold StepWord.endHeight
      rw [hH (2 * k' + 3) le_rfl]; dsimp only [h]; split_ifs <;> omega

/-- Explicit witness family for `j = 0` (`k = 4` or `k ≥ 6`). -/
private theorem eventFreeCount_j0_pos {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) : 0 < eventFreeCount k 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  by_cases hpar : (k' + 2) % 2 = 0
  · -- Even `k ≥ 4`: `1^(k-1), 0, (-1)^(k-1)`
    let y : StepWord (2 * k' + 3) :=
      { val := fun i =>
          if i.val < k' + 1 then .pos
          else if i.val = k' + 1 then .zero
          else .neg
        even_nonzero := by
          intro p hp; split_ifs <;> first | decide | omega }
    let h : ℕ → ℤ := fun r =>
      if r ≤ k' + 1 then (r : ℤ)
      else if r = k' + 2 then (k' + 1 : ℤ)
      else (2 * k' + 3 : ℤ) - (r : ℤ)
    have hH : ∀ r ≤ 2 * k' + 3, y.prefixHeight r = h r :=
      prefixHeight_eq_of_steps y h (by simp [h]) fun r hr => by
        dsimp only [y, h]
        split_ifs <;> simp [Tri.toInt] <;> omega
    refine eventFreeCount_pos_of_witness y ⟨?_, ?_, ?_, ?_, ?_⟩ ?_
    · intro r hr; rw [hH r hr]; dsimp only [h]; split_ifs <;> omega
    · intro p hp ⟨h0, h1⟩; dsimp only [y] at h0 h1; split_ifs at h0 h1; omega
    · intro p hp hpodd hHp
      rw [hH p (by omega)] at hHp; dsimp only [h] at hHp; split_ifs at hHp <;> omega
    · intro p hp2 _ hHp ⟨_, h1, _⟩
      rw [hH p (by omega)] at hHp; dsimp only [h] at hHp
      have hp0 : p = 0 := by split_ifs at hHp <;> omega
      subst hp0; dsimp only [y] at h1; simp [show 1 < k' + 1 by omega] at h1
    · rintro ⟨_, _, hmid, _⟩
      dsimp only [y] at hmid
      simp [show ¬ (2 * k' + 1 < k' + 1) by omega] at hmid
      omega
    · unfold StepWord.endHeight
      rw [hH (2 * k' + 3) le_rfl]; dsimp only [h]; split_ifs <;> omega
  · -- Odd `k ≥ 7`: `1, 1, 1, 0, 1, 0, 1^(k-6), 0, (-1)^(k-2)`
    have hk7 : 5 ≤ k' := by omega
    let y : StepWord (2 * k' + 3) :=
      { val := fun i =>
          if i.val < 3 then .pos
          else if i.val = 3 then .zero
          else if i.val = 4 then .pos
          else if i.val = 5 then .zero
          else if i.val < k' + 2 then .pos
          else if i.val = k' + 2 then .zero
          else .neg
        even_nonzero := by
          intro p hp; split_ifs <;> first | decide | omega }
    let h : ℕ → ℤ := fun r =>
      if r ≤ 3 then (r : ℤ)
      else if r = 4 then 3
      else if r = 5 then 4
      else if r ≤ k' + 2 then (r : ℤ) - 2
      else if r = k' + 3 then (k' : ℤ)
      else (2 * k' + 3 : ℤ) - (r : ℤ)
    have hH : ∀ r ≤ 2 * k' + 3, y.prefixHeight r = h r :=
      prefixHeight_eq_of_steps y h (by simp [h]) fun r hr => by
        dsimp only [y, h]
        by_cases h1 : r < 3
        · have hle1 : r ≤ 3 := by omega
          have hle2 : r + 1 ≤ 3 := by omega
          simp only [h1, hle1, hle2, ↓reduceIte, Tri.toInt]; omega
        · by_cases h2 : r = 3
          · subst h2; simp [Tri.toInt]
          · by_cases h3 : r = 4
            · subst h3; simp [Tri.toInt]
            · by_cases h4 : r = 5
              · subst h4
                have h6le : 6 ≤ k' + 2 := by omega
                simp [h6le, Tri.toInt]
              · by_cases h5 : r < k' + 2
                · have ha : ¬ r ≤ 3 := by omega
                  have hd : r ≤ k' + 2 := by omega
                  have he : ¬ r + 1 ≤ 3 := by omega
                  have hf : r + 1 ≠ 4 := by omega
                  have hg : r + 1 ≠ 5 := by omega
                  have hh : r + 1 ≤ k' + 2 := by omega
                  simp only [h1, h2, h3, h4, h5, ha, hd, he, hf, hg, hh, ↓reduceIte, Tri.toInt]
                  omega
                · by_cases h6 : r = k' + 2
                  · subst h6
                    have hy6 : y.val ⟨k' + 2, hr⟩ = .zero := by
                      dsimp only [y]
                      simp [show ¬ k' + 2 < 3 by omega, show k' + 2 ≠ 3 by omega,
                        show k' + 2 ≠ 4 by omega, show k' + 2 ≠ 5 by omega]
                    have hh6 : h (k' + 2) = (k' : ℤ) := by
                      dsimp only [h]
                      simp [show ¬ k' + 2 ≤ 3 by omega, show k' + 2 ≠ 4 by omega,
                        show k' + 2 ≠ 5 by omega]
                    have hh7 : h (k' + 2 + 1) = (k' : ℤ) := by
                      dsimp only [h]
                      simp [show ¬ k' + 2 + 1 ≤ 3 by omega, show k' + 2 + 1 ≠ 4 by omega,
                        show k' + 2 + 1 ≠ 5 by omega, show ¬ k' + 2 + 1 ≤ k' + 2 by omega,
                        show k' + 2 + 1 = k' + 3 by omega]
                    change h (k' + 2 + 1) = h (k' + 2) + (y.val ⟨k' + 2, hr⟩).toInt
                    rw [hh6, hh7, hy6]; simp [Tri.toInt]
                  · have hyr : y.val ⟨r, hr⟩ = .neg := by
                      dsimp only [y]; simp [h1, h2, h3, h4, h5, h6]
                    have hhr : h r = (2 * k' + 3 : ℤ) - (r : ℤ) := by
                      dsimp only [h]
                      simp only [show ¬ r ≤ 3 by omega, show r ≠ 4 by omega, show r ≠ 5 by omega,
                        show ¬ r ≤ k' + 2 by omega, ↓reduceIte]
                      split_ifs <;> omega
                    have hhr1 : h (r + 1) = (2 * k' + 3 : ℤ) - ((r + 1 : ℕ) : ℤ) := by
                      dsimp only [h]
                      simp only [show ¬ r + 1 ≤ 3 by omega, show r + 1 ≠ 4 by omega,
                        show r + 1 ≠ 5 by omega, show ¬ r + 1 ≤ k' + 2 by omega,
                        show r + 1 ≠ k' + 3 by omega, ↓reduceIte]
                    change h (r + 1) = h r + (y.val ⟨r, hr⟩).toInt
                    rw [hhr, hhr1, hyr]; simp [Tri.toInt]; omega
    refine eventFreeCount_pos_of_witness y ⟨?_, ?_, ?_, ?_, ?_⟩ ?_
    · intro r hr; rw [hH r hr]; dsimp only [h]; split_ifs <;> omega
    · intro p hp ⟨h0, h1⟩
      dsimp only [y] at h0 h1
      by_cases h1p : p < 3
      · by_cases hlt : p + 1 < 3
        · simp [hlt] at h1
        · have heq : p + 1 = 3 := by omega
          simp [heq] at h1
      · by_cases h2p : p = 3
        · subst h2p; simp at h0
        · by_cases h3p : p = 4
          · subst h3p; simp at h1
          · by_cases h4p : p = 5
            · subst h4p; simp at h0
            · by_cases h5p : p < k' + 2
              · by_cases hlt : p + 1 < k' + 2
                · simp [show ¬ p + 1 < 3 by omega, show p + 1 ≠ 3 by omega,
                    show p + 1 ≠ 4 by omega, show p + 1 ≠ 5 by omega, hlt] at h1
                · have heq : p + 1 = k' + 2 := by omega
                  simp only [heq, show ¬ (k' + 2 < 3) by omega, show k' + 2 ≠ 3 by omega,
                    show k' + 2 ≠ 4 by omega, show k' + 2 ≠ 5 by omega,
                    show ¬ (k' + 2 < k' + 2) by omega, ↓reduceIte] at h1
                  cases h1
              · by_cases h6p : p = k' + 2
                · subst h6p
                  simp [show ¬ k' + 2 < 3 by omega, show k' + 2 ≠ 3 by omega,
                    show k' + 2 ≠ 4 by omega, show k' + 2 ≠ 5 by omega] at h0
                · simp [h1p, h2p, h3p, h4p, h5p, h6p] at h0
    · intro p hp hpodd hHp
      rw [hH p (by omega)] at hHp; dsimp only [h] at hHp; split_ifs at hHp <;> omega
    · intro p hp2 _ hHp ⟨_, h1, _⟩
      rw [hH p (by omega)] at hHp; dsimp only [h] at hHp
      have hp0 : p = 0 := by split_ifs at hHp <;> omega
      subst hp0; dsimp only [y] at h1; simp at h1
    · rintro ⟨_, _, hmid, _⟩
      dsimp only [y] at hmid
      have hne1 : ¬ (2 * k' + 1 < 3) := by omega
      have hne2 : 2 * k' + 1 ≠ 3 := by omega
      have hne3 : 2 * k' + 1 ≠ 4 := by omega
      have hne4 : 2 * k' + 1 ≠ 5 := by omega
      have hne5 : ¬ (2 * k' + 1 < k' + 2) := by omega
      simp [hne1, hne2, hne3, hne4, hne5] at hmid
      omega
    · unfold StepWord.endHeight
      rw [hH (2 * k' + 3) le_rfl]; dsimp only [h]; split_ifs <;> omega

/-- **Checker's Addition A1 (Strict Positivity of `f_{k, j}`)**:
For `k = 4` and every `k ≥ 6`, `f_{k, j} > 0` for all `0 ≤ j < 2k`. -/
theorem eventFreeCount_pos {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) {j : ℕ} (hj : j < 2 * k) :
    0 < eventFreeCount k j := by
  rcases hk with rfl | hk6
  · exact eventFreeCount_4_pos j hj
  · induction k, hk6 using Nat.le_induction generalizing j with
    | base =>
      by_cases hj0 : j = 0
      · subst hj0; exact eventFreeCount_j0_pos (Or.inr le_rfl)
      · by_cases hj1 : j = 1
        · subst hj1; exact eventFreeCount_j1_pos (by omega)
        · by_cases hj2 : j = 2
          · subst hj2; exact eventFreeCount_6_2_pos
          · by_cases hj3 : j = 3
            · subst hj3
              have h5 : 0 < eventFreeCount 5 1 := eventFreeCount_j1_pos (by omega)
              have hle : eventFreeCount 5 1 ≤ eventFreeCount 6 3 :=
                eventFreeCount_le_succ (show 2 ≤ 5 by omega) 1
              omega
            · -- `j ≥ 4`: two steps from `k = 4`
              have h4 : 0 < eventFreeCount 4 (j - 4) := eventFreeCount_4_pos (j - 4) (by omega)
              have hle1 : eventFreeCount 4 (j - 4) ≤ eventFreeCount 5 (j - 4 + 2) :=
                eventFreeCount_le_succ (show 2 ≤ 4 by omega) (j - 4)
              have hle2 : eventFreeCount 5 (j - 4 + 2) ≤ eventFreeCount 6 j := by
                have h := eventFreeCount_le_succ (show 2 ≤ 5 by omega) (j - 4 + 2)
                rwa [show j - 4 + 2 + 2 = j by omega] at h
              omega
    | succ k hk6 ih =>
      by_cases hj0 : j = 0
      · subst hj0; exact eventFreeCount_j0_pos (Or.inr (by omega))
      · by_cases hj1 : j = 1
        · subst hj1; exact eventFreeCount_j1_pos (by omega)
        · have hprev := ih (j := j - 2) (by omega)
          have hle := eventFreeCount_le_succ (by omega : 2 ≤ k) (j - 2)
          have heq : j - 2 + 2 = j := by omega
          rw [heq] at hle
          omega

/-- **Corollary of Checker's Addition A1**: For `k = 4` and every `k ≥ 6`, the coefficients of
`D_k` are strictly decreasing on `0 ≤ j < 2k`: `a_j > a_{j + 1}`. -/
theorem D_strictly_decreasing {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) {j : ℕ} (hj : j < 2 * k) :
    (D k).coeff ((j + 1 : ℕ) : ℤ) < (D k).coeff (j : ℤ) := by
  have hdiff := D_diff_eq_eventFree (by omega : 2 ≤ k) j
  have hpos := eventFreeCount_pos hk hj
  omega

end DominoFlips
