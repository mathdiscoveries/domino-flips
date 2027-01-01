/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DominoFlips.Thurston
public import Mathlib.Order.Lattice
public import Mathlib.Order.Cover
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Width-3 Domino Flip Lattice `L_k` and Exact Bijection (Phase 4 Theorem 1 & Lemma 6(a))

Formalizes the exact coordinate lattice `Width3Vec k` (`L_k ⊆ {-1, 0, +1}^(2k-1)`) for the
`3 × 2k` rectangular board (`k ≥ 1`):

- **Theorem 1(a) (`tilingEquivWidth3Vec`)**: Explicit bijection `Tiling (rectBoard 3 (2 * k)) ≃ Width3Vec k`.
- **Theorem 1(b) (`upFlip_iff_unitStepUp`)**: Oriented up-flips on `3 × 2k` correspond exactly to
  increasing a single coordinate of `v ∈ Width3Vec k` by `+1`.
- **Theorem 1(c)**: `Width3Vec k` is a distributive lattice (closed under componentwise `min`/`max`),
  its cover relations are exactly `UnitStepUp`, `botVec k` is the unique minimal element, and
  for `k ≥ 1`, every tiling `T` has flip-rank `(2 * k - 1) + (tilingToVec T).coordSum` (top rank `4 * k - 2`).
- **Theorem 1(d)** gives `T.psi = (tilingToVec T).coordSum` and `T.totalHorizWeight = k + (tilingToVec T).coordSum` for `k ≥ 1`.
- **Lemma 6(a)**: `Width3Vec k` is order-isomorphic to the lattice of order ideals of the
  chain-of-hexagons poset `HexagonElem k`. The ideal type is `HexOrderIdeal k`, with ideal size equal to rank.
-/

@[expose] public section

namespace DominoFlips

/-! ## The Three-Value Coordinate Type `Tri = {-1, 0, +1}` -/

/-- Coordinate value in `{-1, 0, +1}`. -/
inductive Tri : Type
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

namespace Tri

def toInt : Tri → ℤ
  | neg => -1
  | zero => 0
  | pos => 1

def toNat : Tri → ℕ
  | neg => 0
  | zero => 1
  | pos => 2

def negate : Tri → Tri
  | neg => pos
  | zero => zero
  | pos => neg

theorem toInt_injective : Function.Injective Tri.toInt := by
  intro a b h
  cases a <;> cases b <;> simp [toInt] at h ⊢

theorem toNat_injective : Function.Injective Tri.toNat := by
  intro a b h
  cases a <;> cases b <;> simp [toNat] at h ⊢

theorem toInt_negate (t : Tri) : t.negate.toInt = - t.toInt := by
  cases t <;> rfl

theorem negate_negate (t : Tri) : t.negate.negate = t := by
  cases t <;> rfl

instance : LinearOrder Tri :=
  LinearOrder.lift' Tri.toNat Tri.toNat_injective

theorem le_iff_toInt_le (a b : Tri) : a ≤ b ↔ a.toInt ≤ b.toInt := by
  change a.toNat ≤ b.toNat ↔ a.toInt ≤ b.toInt
  cases a <;> cases b <;> decide

theorem lt_iff_toInt_lt (a b : Tri) : a < b ↔ a.toInt < b.toInt := by
  change a.toNat < b.toNat ↔ a.toInt < b.toInt
  cases a <;> cases b <;> decide

theorem inf_eq_pos_iff (a b : Tri) : a ⊓ b = .pos ↔ a = .pos ∧ b = .pos := by
  cases a <;> cases b <;> decide

theorem inf_eq_neg_iff (a b : Tri) : a ⊓ b = .neg ↔ a = .neg ∨ b = .neg := by
  cases a <;> cases b <;> decide

theorem sup_eq_neg_iff (a b : Tri) : a ⊔ b = .neg ↔ a = .neg ∧ b = .neg := by
  cases a <;> cases b <;> decide

theorem sup_eq_pos_iff (a b : Tri) : a ⊔ b = .pos ↔ a = .pos ∨ b = .pos := by
  cases a <;> cases b <;> decide

instance : Fintype Tri where
  elems := {.neg, .zero, .pos}
  complete := fun t => by cases t <;> simp

end Tri

/-! ## The Lattice `L_k` (`Width3Vec k`) -/

/-- Predicate characterizing `L_k ⊆ {-1, 0, +1}^(2k-1)`:
whenever an inter-slice coordinate `2*i + 1` is nonzero, both adjacent slice coordinates
`2*i` and `2*i + 2` equal it. -/
def IsWidth3Vec (k : ℕ) (v : Fin (2 * k - 1) → Tri) : Prop :=
  ∀ (i : ℕ) (hi : 2 * i + 2 < 2 * k - 1),
    v ⟨2 * i + 1, by omega⟩ ≠ .zero →
    v ⟨2 * i, by omega⟩ = v ⟨2 * i + 1, by omega⟩ ∧
    v ⟨2 * i + 2, hi⟩ = v ⟨2 * i + 1, by omega⟩

instance instDecidableIsWidth3Vec (k : ℕ) (v : Fin (2 * k - 1) → Tri) :
    Decidable (IsWidth3Vec k v) :=
  decidable_of_iff
    (∀ i : Fin k, ∀ hi : 2 * i.val + 2 < 2 * k - 1,
      v ⟨2 * i.val + 1, by omega⟩ ≠ .zero →
      v ⟨2 * i.val, by omega⟩ = v ⟨2 * i.val + 1, by omega⟩ ∧
      v ⟨2 * i.val + 2, hi⟩ = v ⟨2 * i.val + 1, by omega⟩)
    ⟨fun h i hi => h ⟨i, by omega⟩ hi, fun h i hi => h i.val hi⟩

/-- Elements of the width-3 flip lattice `L_k`. -/
structure Width3Vec (k : ℕ) : Type where
  val : Fin (2 * k - 1) → Tri
  bond : IsWidth3Vec k val
  deriving DecidableEq

namespace Width3Vec

@[ext]
theorem ext {k : ℕ} {v w : Width3Vec k} (h : ∀ p, v.val p = w.val p) : v = w := by
  cases v; cases w; simp only [mk.injEq]; funext p; exact h p

instance instFintype (k : ℕ) : Fintype (Width3Vec k) :=
  Fintype.ofEquiv {v : Fin (2 * k - 1) → Tri // IsWidth3Vec k v}
    { toFun := fun ⟨v, hv⟩ => ⟨v, hv⟩
      invFun := fun ⟨v, hv⟩ => ⟨v, hv⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Sum of coordinates `∑_p v_p ∈ [-(2k-1), 2k-1]`. -/
def coordSum {k : ℕ} (v : Width3Vec k) : ℤ :=
  ∑ p : Fin (2 * k - 1), (v.val p).toInt

theorem coordSum_bounds {k : ℕ} (v : Width3Vec k) :
    -((2 * k - 1 : ℕ) : ℤ) ≤ v.coordSum ∧ v.coordSum ≤ ((2 * k - 1 : ℕ) : ℤ) := by
  unfold coordSum
  have h1 : ∀ p : Fin (2 * k - 1), (-1 : ℤ) ≤ (v.val p).toInt ∧ (v.val p).toInt ≤ 1 := by
    intro p; cases v.val p <;> simp [Tri.toInt]
  constructor
  · calc
      -((2 * k - 1 : ℕ) : ℤ) = ∑ _p : Fin (2 * k - 1), (-1 : ℤ) := by simp
      _ ≤ ∑ p : Fin (2 * k - 1), (v.val p).toInt := Finset.sum_le_sum fun p _ => (h1 p).1
  · calc
      ∑ p : Fin (2 * k - 1), (v.val p).toInt ≤ ∑ _p : Fin (2 * k - 1), (1 : ℤ) :=
        Finset.sum_le_sum fun p _ => (h1 p).2
      _ = ((2 * k - 1 : ℕ) : ℤ) := by simp

/-- Lowest vector `(-1, ..., -1) ∈ L_k`. -/
def botVec (k : ℕ) : Width3Vec k where
  val := fun _ => .neg
  bond := fun _ _ _ => ⟨rfl, rfl⟩

/-- Middle all-zero vector `(0, ..., 0) ∈ L_k`. -/
def zeroVec (k : ℕ) : Width3Vec k where
  val := fun _ => .zero
  bond := fun _ _ h => absurd rfl h

/-- Highest vector `(+1, ..., +1) ∈ L_k`. -/
def topVec (k : ℕ) : Width3Vec k where
  val := fun _ => .pos
  bond := fun _ _ _ => ⟨rfl, rfl⟩

/-- Coordinatewise negation `-v ∈ L_k`. -/
def negate {k : ℕ} (v : Width3Vec k) : Width3Vec k where
  val := fun p => (v.val p).negate
  bond := by
    intro i hi hne
    dsimp only at hne ⊢
    have hne' : v.val ⟨2 * i + 1, by omega⟩ ≠ .zero := by
      intro hz; apply hne; rw [hz]; rfl
    rcases v.bond i hi hne' with ⟨h1, h2⟩
    exact ⟨congrArg Tri.negate h1, congrArg Tri.negate h2⟩

theorem coordSum_botVec (k : ℕ) : (botVec k).coordSum = -((2 * k - 1 : ℕ) : ℤ) := by
  simp [coordSum, botVec, Tri.toInt]

theorem coordSum_zeroVec (k : ℕ) : (zeroVec k).coordSum = 0 := by
  simp [coordSum, zeroVec, Tri.toInt]

theorem coordSum_topVec (k : ℕ) : (topVec k).coordSum = ((2 * k - 1 : ℕ) : ℤ) := by
  simp [coordSum, topVec, Tri.toInt]

theorem coordSum_negate {k : ℕ} (v : Width3Vec k) : v.negate.coordSum = -v.coordSum := by
  simp only [coordSum, negate, Tri.toInt_negate, Finset.sum_neg_distrib]

theorem negate_negate {k : ℕ} (v : Width3Vec k) : v.negate.negate = v := by
  ext p; exact (v.val p).negate_negate

/-! ### Distributive Lattice Structure on `L_k` (Theorem 1(c)) -/

theorem bond_inf {k : ℕ} (v w : Width3Vec k) :
    IsWidth3Vec k (fun p => v.val p ⊓ w.val p) := by
  intro i hi hne
  dsimp only at hne ⊢
  cases h : v.val ⟨2 * i + 1, by omega⟩ ⊓ w.val ⟨2 * i + 1, by omega⟩ with
  | zero => exact absurd h hne
  | pos =>
    rcases (Tri.inf_eq_pos_iff _ _).mp h with ⟨hv, hw⟩
    rcases v.bond i hi (by simp [hv]) with ⟨hv1, hv2⟩
    rcases w.bond i hi (by simp [hw]) with ⟨hw1, hw2⟩
    rw [hv1, hv2, hw1, hw2, hv, hw]
    exact ⟨rfl, rfl⟩
  | neg =>
    rcases (Tri.inf_eq_neg_iff _ _).mp h with hv | hw
    · rcases v.bond i hi (by simp [hv]) with ⟨hv1, hv2⟩
      rw [hv1, hv2, hv]
      exact ⟨(Tri.inf_eq_neg_iff _ _).mpr (Or.inl rfl), (Tri.inf_eq_neg_iff _ _).mpr (Or.inl rfl)⟩
    · rcases w.bond i hi (by simp [hw]) with ⟨hw1, hw2⟩
      rw [hw1, hw2, hw]
      exact ⟨(Tri.inf_eq_neg_iff _ _).mpr (Or.inr rfl), (Tri.inf_eq_neg_iff _ _).mpr (Or.inr rfl)⟩

theorem bond_sup {k : ℕ} (v w : Width3Vec k) :
    IsWidth3Vec k (fun p => v.val p ⊔ w.val p) := by
  intro i hi hne
  dsimp only at hne ⊢
  cases h : v.val ⟨2 * i + 1, by omega⟩ ⊔ w.val ⟨2 * i + 1, by omega⟩ with
  | zero => exact absurd h hne
  | neg =>
    rcases (Tri.sup_eq_neg_iff _ _).mp h with ⟨hv, hw⟩
    rcases v.bond i hi (by simp [hv]) with ⟨hv1, hv2⟩
    rcases w.bond i hi (by simp [hw]) with ⟨hw1, hw2⟩
    rw [hv1, hv2, hw1, hw2, hv, hw]
    exact ⟨rfl, rfl⟩
  | pos =>
    rcases (Tri.sup_eq_pos_iff _ _).mp h with hv | hw
    · rcases v.bond i hi (by simp [hv]) with ⟨hv1, hv2⟩
      rw [hv1, hv2, hv]
      exact ⟨(Tri.sup_eq_pos_iff _ _).mpr (Or.inl rfl), (Tri.sup_eq_pos_iff _ _).mpr (Or.inl rfl)⟩
    · rcases w.bond i hi (by simp [hw]) with ⟨hw1, hw2⟩
      rw [hw1, hw2, hw]
      exact ⟨(Tri.sup_eq_pos_iff _ _).mpr (Or.inr rfl), (Tri.sup_eq_pos_iff _ _).mpr (Or.inr rfl)⟩

instance instDistribLattice (k : ℕ) : DistribLattice (Width3Vec k) where
  le v w := ∀ p, v.val p ≤ w.val p
  lt v w := (∀ p, v.val p ≤ w.val p) ∧ ¬ (∀ p, w.val p ≤ v.val p)
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 p := le_trans (h1 p) (h2 p)
  le_antisymm _ _ h1 h2 := Width3Vec.ext fun p => le_antisymm (h1 p) (h2 p)
  lt_iff_le_not_ge _ _ := Iff.rfl
  sup v w := ⟨fun p => v.val p ⊔ w.val p, bond_sup v w⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h1 h2 p := sup_le (h1 p) (h2 p)
  inf v w := ⟨fun p => v.val p ⊓ w.val p, bond_inf v w⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h1 h2 p := le_inf (h1 p) (h2 p)
  le_sup_inf _ _ _ _ := le_sup_inf

theorem le_iff {k : ℕ} {v w : Width3Vec k} : v ≤ w ↔ ∀ p, v.val p ≤ w.val p := Iff.rfl

theorem botVec_le {k : ℕ} (v : Width3Vec k) : botVec k ≤ v := by
  intro p; change Tri.neg ≤ v.val p; cases v.val p <;> decide

theorem le_topVec {k : ℕ} (v : Width3Vec k) : v ≤ topVec k := by
  intro p; change v.val p ≤ Tri.pos; cases v.val p <;> decide

/-- Single-coordinate unit increase `w = v + e_p` inside `L_k`. -/
def UnitStepUp {k : ℕ} (v w : Width3Vec k) : Prop :=
  ∃ p : Fin (2 * k - 1),
    (w.val p).toInt = (v.val p).toInt + 1 ∧ ∀ q, q ≠ p → w.val q = v.val q

theorem coordSum_of_unitStepUp {k : ℕ} {v w : Width3Vec k} (h : UnitStepUp v w) :
    w.coordSum = v.coordSum + 1 := by
  rcases h with ⟨p, hp, hother⟩
  unfold coordSum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have hrest : ∑ q ∈ Finset.univ.erase p, (w.val q).toInt =
      ∑ q ∈ Finset.univ.erase p, (v.val q).toInt :=
    Finset.sum_congr rfl fun q hq => congrArg Tri.toInt (hother q (Finset.ne_of_mem_erase hq))
  omega

theorem lt_of_unitStepUp {k : ℕ} {v w : Width3Vec k} (h : UnitStepUp v w) : v < w := by
  rcases h with ⟨p, hp, hother⟩
  rw [lt_iff_le_and_ne]
  refine ⟨fun q => ?_, fun heq => ?_⟩
  · by_cases hq : q = p
    · subst hq; rw [Tri.le_iff_toInt_le]; omega
    · rw [hother q hq]
  · have := congrArg (fun x : Width3Vec k => (x.val p).toInt) heq
    omega

/-- Helper: setting coordinate `p` of `v` to `t`. -/
def updateFn {k : ℕ} (v : Fin (2 * k - 1) → Tri) (p : Fin (2 * k - 1)) (t : Tri) :
    Fin (2 * k - 1) → Tri :=
  fun q => if q = p then t else v q

/-- Cover-existence lemma (Phase 4 §3.1, 4 cases): whenever `v < w` in `L_k`, there exists
`u ∈ L_k` with `UnitStepUp v u` and `u ≤ w`. -/
theorem exists_unitStepUp_le {k : ℕ} (hk : 1 ≤ k) {v w : Width3Vec k} (hlt : v < w) :
    ∃ u : Width3Vec k, UnitStepUp v u ∧ u ≤ w := by
  have hex : ∃ p : Fin (2 * k - 1), v.val p < w.val p := by
    by_contra hall
    push Not at hall
    exact (not_le_of_gt hlt) hall
  have case1 : ∀ (i : ℕ) (hi : 2 * i + 2 < 2 * k - 1),
      v.val ⟨2 * i + 1, by omega⟩ = .neg →
      v.val ⟨2 * i + 1, by omega⟩ < w.val ⟨2 * i + 1, by omega⟩ →
      ∃ u : Width3Vec k, UnitStepUp v u ∧ u ≤ w := by
    intro i hi hv hvw
    let p : Fin (2 * k - 1) := ⟨2 * i + 1, by omega⟩
    have hbond : IsWidth3Vec k (updateFn v.val p .zero) := by
      intro j hj hne
      unfold updateFn at hne ⊢
      have hne_jp : (⟨2 * j + 1, by omega⟩ : Fin (2 * k - 1)) ≠ p := by
        intro heq; simp [heq] at hne
      have hne0 : (⟨2 * j, by omega⟩ : Fin (2 * k - 1)) ≠ p := by
        intro heq; have := congrArg Fin.val heq; dsimp only [p] at this; omega
      have hne2 : (⟨2 * j + 2, hj⟩ : Fin (2 * k - 1)) ≠ p := by
        intro heq; have := congrArg Fin.val heq; dsimp only [p] at this; omega
      simp only [hne_jp, hne0, hne2, ↓reduceIte] at hne ⊢
      exact v.bond j hj hne
    refine ⟨⟨updateFn v.val p .zero, hbond⟩, ⟨p, ?_, ?_⟩, ?_⟩
    · simp only [updateFn, ↓reduceIte, p, hv]; rfl
    · intro q hq; simp [updateFn, hq]
    · intro q
      by_cases hq : q = p
      · subst hq; simp only [updateFn, ↓reduceIte]
        rw [Tri.lt_iff_toInt_lt] at hvw
        rw [Tri.le_iff_toInt_le]
        simp only [p, hv, Tri.toInt] at hvw ⊢; omega
      · simp only [updateFn, hq, ↓reduceIte]; exact hlt.le q
  have case2 : ∀ (i : ℕ) (hi : 2 * i < 2 * k - 1),
      v.val ⟨2 * i, hi⟩ = .zero →
      v.val ⟨2 * i, hi⟩ < w.val ⟨2 * i, hi⟩ →
      ∃ u : Width3Vec k, UnitStepUp v u ∧ u ≤ w := by
    intro i hi hv hvw
    let p : Fin (2 * k - 1) := ⟨2 * i, hi⟩
    have hbond : IsWidth3Vec k (updateFn v.val p .pos) := by
      intro j hj hne
      unfold updateFn at hne ⊢
      have hne1 : (⟨2 * j + 1, by omega⟩ : Fin (2 * k - 1)) ≠ p := by
        intro heq; have := congrArg Fin.val heq; dsimp only [p] at this; omega
      simp only [hne1, ↓reduceIte] at hne ⊢
      rcases v.bond j hj hne with ⟨h1, h2⟩
      have hne0 : (⟨2 * j, by omega⟩ : Fin (2 * k - 1)) ≠ p := by
        intro heq
        have : v.val ⟨2 * j, by omega⟩ = .zero := by rw [heq]; exact hv
        exact hne (h1.symm.trans this)
      have hne2 : (⟨2 * j + 2, hj⟩ : Fin (2 * k - 1)) ≠ p := by
        intro heq
        have : v.val ⟨2 * j + 2, hj⟩ = .zero := by rw [heq]; exact hv
        exact hne (h2.symm.trans this)
      simp only [hne0, hne2, ↓reduceIte]
      exact ⟨h1, h2⟩
    refine ⟨⟨updateFn v.val p .pos, hbond⟩, ⟨p, ?_, ?_⟩, ?_⟩
    · simp only [updateFn, ↓reduceIte, p, hv]; rfl
    · intro q hq; simp [updateFn, hq]
    · intro q
      by_cases hq : q = p
      · subst hq; simp only [updateFn, ↓reduceIte]
        rw [Tri.lt_iff_toInt_lt] at hvw
        rw [Tri.le_iff_toInt_le]
        simp only [p, hv, Tri.toInt] at hvw ⊢; omega
      · simp only [updateFn, hq, ↓reduceIte]; exact hlt.le q
  have case3 : ∀ (i : ℕ) (hi : 2 * i < 2 * k - 1),
      v.val ⟨2 * i, hi⟩ = .neg →
      v.val ⟨2 * i, hi⟩ < w.val ⟨2 * i, hi⟩ →
      ∃ u : Width3Vec k, UnitStepUp v u ∧ u ≤ w := by
    intro i hi hv hvw
    by_cases hL : ∃ h1 : 1 ≤ i, v.val ⟨2 * (i - 1) + 1, by omega⟩ ≠ .zero
    · rcases hL with ⟨h1, hneL⟩
      have hi' : 2 * (i - 1) + 2 < 2 * k - 1 := by omega
      rcases v.bond (i - 1) hi' hneL with ⟨_, hright⟩
      have heq_idx : (⟨2 * (i - 1) + 2, hi'⟩ : Fin (2 * k - 1)) = ⟨2 * i, hi⟩ := by
        ext; dsimp only; omega
      rw [heq_idx, hv] at hright
      have hvL : v.val ⟨2 * (i - 1) + 1, by omega⟩ = .neg := hright.symm
      have hwL : v.val ⟨2 * (i - 1) + 1, by omega⟩ < w.val ⟨2 * (i - 1) + 1, by omega⟩ := by
        rw [hvL]
        by_contra hnot
        have hwLneg : w.val ⟨2 * (i - 1) + 1, by omega⟩ = .neg := by
          cases h' : w.val ⟨2 * (i - 1) + 1, by omega⟩
          · rfl
          · exfalso; apply hnot; rw [h']; decide
          · exfalso; apply hnot; rw [h']; decide
        rcases w.bond (i - 1) hi' (by simp [hwLneg]) with ⟨_, hwr⟩
        rw [heq_idx, hwLneg] at hwr
        rw [hv, hwr] at hvw
        exact lt_irrefl _ hvw
      exact case1 (i - 1) hi' hvL hwL
    · by_cases hR : ∃ h2 : 2 * i + 2 < 2 * k - 1, v.val ⟨2 * i + 1, by omega⟩ ≠ .zero
      · rcases hR with ⟨h2, hneR⟩
        rcases v.bond i h2 hneR with ⟨hleft, _⟩
        rw [hv] at hleft
        have hvR : v.val ⟨2 * i + 1, by omega⟩ = .neg := hleft.symm
        have hwR : v.val ⟨2 * i + 1, by omega⟩ < w.val ⟨2 * i + 1, by omega⟩ := by
          rw [hvR]
          by_contra hnot
          have hwRneg : w.val ⟨2 * i + 1, by omega⟩ = .neg := by
            cases h' : w.val ⟨2 * i + 1, by omega⟩
            · rfl
            · exfalso; apply hnot; rw [h']; decide
            · exfalso; apply hnot; rw [h']; decide
          rcases w.bond i h2 (by simp [hwRneg]) with ⟨hwl, _⟩
          rw [hv, hwl, hwRneg] at hvw
          exact lt_irrefl _ hvw
        exact case1 i h2 hvR hwR
      · let p : Fin (2 * k - 1) := ⟨2 * i, hi⟩
        have hbond : IsWidth3Vec k (updateFn v.val p .zero) := by
          intro j hj hne
          unfold updateFn at hne ⊢
          have hne1 : (⟨2 * j + 1, by omega⟩ : Fin (2 * k - 1)) ≠ p := by
            intro heq; have := congrArg Fin.val heq; dsimp only [p] at this; omega
          simp only [hne1, ↓reduceIte] at hne ⊢
          have hne0 : (⟨2 * j, by omega⟩ : Fin (2 * k - 1)) ≠ p := by
            intro heq
            have hje : j = i := by have := congrArg Fin.val heq; dsimp only [p] at this; omega
            subst hje; exact hR ⟨hj, hne⟩
          have hne2 : (⟨2 * j + 2, hj⟩ : Fin (2 * k - 1)) ≠ p := by
            intro heq
            have hje : j + 1 = i := by have := congrArg Fin.val heq; dsimp only [p] at this; omega
            have h1 : 1 ≤ i := by omega
            have hje' : j = i - 1 := by omega
            subst hje'
            exact hL ⟨h1, hne⟩
          simp only [hne0, hne2, ↓reduceIte]
          exact v.bond j hj hne
        refine ⟨⟨updateFn v.val p .zero, hbond⟩, ⟨p, ?_, ?_⟩, ?_⟩
        · simp only [updateFn, ↓reduceIte, p, hv]; rfl
        · intro q hq; simp [updateFn, hq]
        · intro q
          by_cases hq : q = p
          · subst hq; simp only [updateFn, ↓reduceIte]
            rw [Tri.lt_iff_toInt_lt] at hvw
            rw [Tri.le_iff_toInt_le]
            simp only [p, hv, Tri.toInt] at hvw ⊢; omega
          · simp only [updateFn, hq, ↓reduceIte]; exact hlt.le q
  rcases hex with ⟨p, hp⟩
  by_cases hpar : p.val % 2 = 0
  · obtain ⟨i, hi_eq⟩ : ∃ i, p.val = 2 * i := ⟨p.val / 2, by omega⟩
    have hi : 2 * i < 2 * k - 1 := by omega
    have hp_eq : p = ⟨2 * i, hi⟩ := Fin.ext hi_eq
    rw [hp_eq] at hp
    cases hv : v.val ⟨2 * i, hi⟩ with
    | neg => exact case3 i hi hv hp
    | zero => exact case2 i hi hv hp
    | pos =>
      rw [hv, Tri.lt_iff_toInt_lt] at hp
      cases hw : w.val ⟨2 * i, hi⟩ <;> simp [hw, Tri.toInt] at hp
  · obtain ⟨i, hi_eq⟩ : ∃ i, p.val = 2 * i + 1 := ⟨p.val / 2, by omega⟩
    have hi2 : 2 * i + 2 < 2 * k - 1 := by omega
    have hp_eq : p = ⟨2 * i + 1, by omega⟩ := Fin.ext hi_eq
    rw [hp_eq] at hp
    cases hv : v.val ⟨2 * i + 1, by omega⟩ with
    | neg => exact case1 i hi2 hv hp
    | zero =>
      have hwpos : w.val ⟨2 * i + 1, by omega⟩ = .pos := by
        rw [hv, Tri.lt_iff_toInt_lt] at hp
        cases hw' : w.val ⟨2 * i + 1, by omega⟩ <;> simp [hw', Tri.toInt] at hp ⊢
      rcases w.bond i hi2 (by simp [hwpos]) with ⟨hw0, hw2⟩
      rw [hwpos] at hw0 hw2
      by_cases h0 : v.val ⟨2 * i, by omega⟩ = .pos
      · by_cases h2 : v.val ⟨2 * i + 2, hi2⟩ = .pos
        · let p0 : Fin (2 * k - 1) := ⟨2 * i + 1, by omega⟩
          have hbond : IsWidth3Vec k (updateFn v.val p0 .pos) := by
            intro j hj hne
            unfold updateFn at hne ⊢
            by_cases hji : j = i
            · subst hji
              have hne0 : (⟨2 * j, by omega⟩ : Fin (2 * k - 1)) ≠ p0 := by
                intro heq; have := congrArg Fin.val heq; dsimp only [p0] at this; omega
              have hne2 : (⟨2 * j + 2, hj⟩ : Fin (2 * k - 1)) ≠ p0 := by
                intro heq; have := congrArg Fin.val heq; dsimp only [p0] at this; omega
              simp only [hne0, hne2, p0, ↓reduceIte, h0, h2, and_self]
            · have hne1 : (⟨2 * j + 1, by omega⟩ : Fin (2 * k - 1)) ≠ p0 := by
                intro heq; have := congrArg Fin.val heq; dsimp only [p0] at this; omega
              have hne0 : (⟨2 * j, by omega⟩ : Fin (2 * k - 1)) ≠ p0 := by
                intro heq; have := congrArg Fin.val heq; dsimp only [p0] at this; omega
              have hne2 : (⟨2 * j + 2, hj⟩ : Fin (2 * k - 1)) ≠ p0 := by
                intro heq; have := congrArg Fin.val heq; dsimp only [p0] at this; omega
              simp only [hne1, hne0, hne2, ↓reduceIte] at hne ⊢
              exact v.bond j hj hne
          refine ⟨⟨updateFn v.val p0 .pos, hbond⟩, ⟨p0, ?_, ?_⟩, ?_⟩
          · simp only [updateFn, ↓reduceIte, p0, hv]; rfl
          · intro q hq; simp [updateFn, hq]
          · intro q
            by_cases hq : q = p0
            · subst hq; simp only [updateFn, ↓reduceIte, p0, hwpos]; exact le_rfl
            · simp only [updateFn, hq, ↓reduceIte]; exact hlt.le q
        · have hv2lt : v.val ⟨2 * i + 2, hi2⟩ < w.val ⟨2 * i + 2, hi2⟩ := by
            rw [hw2]
            cases hv2 : v.val ⟨2 * i + 2, hi2⟩ with
            | pos => exact absurd hv2 h2
            | zero => decide
            | neg => decide
          cases hv2 : v.val ⟨2 * i + 2, hi2⟩ with
          | neg => exact case3 (i + 1) (by omega) hv2 hv2lt
          | zero => exact case2 (i + 1) (by omega) hv2 hv2lt
          | pos => exact absurd hv2 h2
      · have hv0lt : v.val ⟨2 * i, by omega⟩ < w.val ⟨2 * i, by omega⟩ := by
          rw [hw0]
          cases hv0 : v.val ⟨2 * i, by omega⟩ with
          | pos => exact absurd hv0 h0
          | zero => decide
          | neg => decide
        cases hv0 : v.val ⟨2 * i, by omega⟩ with
        | neg => exact case3 i (by omega) hv0 hv0lt
        | zero => exact case2 i (by omega) hv0 hv0lt
        | pos => exact absurd hv0 h0
    | pos =>
      rw [hv, Tri.lt_iff_toInt_lt] at hp
      cases hw : w.val ⟨2 * i + 1, by omega⟩ <;> simp [hw, Tri.toInt] at hp

/-- Cover relations of `(L_k, ≤)` are exactly single-coordinate unit increases (`Theorem 1(c)`). -/
theorem covBy_iff_unitStepUp {k : ℕ} (hk : 1 ≤ k) {v w : Width3Vec k} :
    v ⋖ w ↔ UnitStepUp v w := by
  constructor
  · intro hcov
    rcases exists_unitStepUp_le hk hcov.lt with ⟨u, hstep, hule⟩
    have hvu : v < u := lt_of_unitStepUp hstep
    have huw : u = w := by
      rcases lt_or_eq_of_le hule with hlt | heq
      · exact absurd hlt (fun h => hcov.2 hvu h)
      · exact heq
    exact huw ▸ hstep
  · intro hstep
    refine ⟨lt_of_unitStepUp hstep, fun u hvu huw => ?_⟩
    have hsum_v : v.coordSum < u.coordSum := by
      have hex : ∃ p, v.val p < u.val p := by
        by_contra hall; push Not at hall; exact (not_le_of_gt hvu) hall
      rcases hex with ⟨p, hp⟩
      unfold coordSum
      exact Finset.sum_lt_sum (fun q _ => (Tri.le_iff_toInt_le _ _).mp (hvu.le q))
        ⟨p, Finset.mem_univ p, (Tri.lt_iff_toInt_lt _ _).mp hp⟩
    have hsum_u : u.coordSum < w.coordSum := by
      have hex : ∃ p, u.val p < w.val p := by
        by_contra hall; push Not at hall; exact (not_le_of_gt huw) hall
      rcases hex with ⟨p, hp⟩
      unfold coordSum
      exact Finset.sum_lt_sum (fun q _ => (Tri.le_iff_toInt_le _ _).mp (huw.le q))
        ⟨p, Finset.mem_univ p, (Tri.lt_iff_toInt_lt _ _).mp hp⟩
    have hstep_sum := coordSum_of_unitStepUp hstep
    omega

/-- Directed path of `UnitStepUp` steps in `L_k`. -/
inductive StepPath {k : ℕ} : ℕ → Width3Vec k → Width3Vec k → Prop
  | refl (v : Width3Vec k) : StepPath 0 v v
  | step {n : ℕ} {v u w : Width3Vec k} : UnitStepUp v u → StepPath n u w → StepPath (n + 1) v w

/-- Every pair `v ≤ w` in `L_k` is joined by a `StepPath` of length `(w.coordSum - v.coordSum).toNat`. -/
theorem exists_stepPath_of_le {k : ℕ} (hk : 1 ≤ k) {v w : Width3Vec k} (hle : v ≤ w) :
    StepPath (w.coordSum - v.coordSum).toNat v w := by
  have hsum_le : v.coordSum ≤ w.coordSum :=
    Finset.sum_le_sum fun p _ => (Tri.le_iff_toInt_le _ _).mp (hle p)
  generalize hd : (w.coordSum - v.coordSum).toNat = d
  induction d generalizing v with
  | zero =>
    have heq : v = w := by
      by_contra hne
      have hlt : v < w := lt_of_le_of_ne hle hne
      rcases exists_unitStepUp_le hk hlt with ⟨u, hstep, hule⟩
      have h1 := coordSum_of_unitStepUp hstep
      have h2 : u.coordSum ≤ w.coordSum :=
        Finset.sum_le_sum fun p _ => (Tri.le_iff_toInt_le _ _).mp (hule p)
      omega
    subst heq; exact StepPath.refl v
  | succ d ih =>
    have hne : v ≠ w := by rintro rfl; omega
    have hlt : v < w := lt_of_le_of_ne hle hne
    rcases exists_unitStepUp_le hk hlt with ⟨u, hstep, hule⟩
    have h1 := coordSum_of_unitStepUp hstep
    have h2 : u.coordSum ≤ w.coordSum :=
      Finset.sum_le_sum fun p _ => (Tri.le_iff_toInt_le _ _).mp (hule p)
    have hd' : (w.coordSum - u.coordSum).toNat = d := by omega
    exact StepPath.step hstep (ih hule h2 hd')

end Width3Vec

/-! ## Bijection Between `3 × 2k` Domino Tilings and `Width3Vec k` (Theorem 1(a),(b),(d)) -/

/-- Crossing indicator across vertical grid line `x` (between column `x - 1` and column `x`)
in row `r ∈ {0, 1, 2}`: `false` at `x = 0`. -/
def crossRow {k : ℕ} (T : Tiling (rectBoard 3 (2 * k))) (x r : ℕ) : Bool :=
  match x with
  | 0 => false
  | x' + 1 => decide (Domino.horiz r x' ∈ T.doms)

/-- The 3-bit crossing pattern across vertical line `x`. -/
def crossPat {k : ℕ} (T : Tiling (rectBoard 3 (2 * k))) (x : ℕ) : Bool × Bool × Bool :=
  (crossRow T x 0, crossRow T x 1, crossRow T x 2)

theorem crossPat_zero {k : ℕ} (T : Tiling (rectBoard 3 (2 * k))) :
    crossPat T 0 = (false, false, false) := rfl

theorem crossPat_end {k : ℕ} (T : Tiling (rectBoard 3 (2 * k))) :
    crossPat T (2 * k) = (false, false, false) := by
  cases k with
  | zero => rfl
  | succ k' =>
    have hnot : ∀ r, Domino.horiz r (2 * (k' + 1) - 1) ∉ T.doms := by
      intro r hmem
      have hc := T.subset_board _ hmem (by simp [Domino.cells] : (r, 2 * (k' + 1) - 1 + 1) ∈ _)
      rw [mem_rectBoard] at hc
      omega
    have h0 : crossRow T (2 * (k' + 1)) 0 = false := by
      change decide (Domino.horiz 0 (2 * (k' + 1) - 1) ∈ T.doms) = false
      simp [hnot 0]
    have h1 : crossRow T (2 * (k' + 1)) 1 = false := by
      change decide (Domino.horiz 1 (2 * (k' + 1) - 1) ∈ T.doms) = false
      simp [hnot 1]
    have h2 : crossRow T (2 * (k' + 1)) 2 = false := by
      change decide (Domino.horiz 2 (2 * (k' + 1) - 1) ∈ T.doms) = false
      simp [hnot 2]
    simp [crossPat, h0, h1, h2]

/-- Single-column domino constraint across column `c < 2 * k`. -/
theorem col_transition {k : ℕ} (T : Tiling (rectBoard 3 (2 * k))) {c : ℕ} (hc : c < 2 * k) :
    (crossRow T c 0 = true → crossRow T (c + 1) 0 = false ∧ Domino.vert 0 c ∉ T.doms) ∧
    (crossRow T c 0 = false → (crossRow T (c + 1) 0 = true ∧ Domino.vert 0 c ∉ T.doms) ∨
      (crossRow T (c + 1) 0 = false ∧ Domino.vert 0 c ∈ T.doms)) ∧
    (crossRow T c 2 = true → crossRow T (c + 1) 2 = false ∧ Domino.vert 1 c ∉ T.doms) ∧
    (crossRow T c 2 = false → (crossRow T (c + 1) 2 = true ∧ Domino.vert 1 c ∉ T.doms) ∨
      (crossRow T (c + 1) 2 = false ∧ Domino.vert 1 c ∈ T.doms)) ∧
    (Domino.vert 0 c ∈ T.doms →
      crossRow T c 1 = false ∧ crossRow T (c + 1) 1 = false ∧ Domino.vert 1 c ∉ T.doms) ∧
    (Domino.vert 1 c ∈ T.doms →
      crossRow T c 1 = false ∧ crossRow T (c + 1) 1 = false ∧ Domino.vert 0 c ∉ T.doms) ∧
    (crossRow T c 1 = true →
      crossRow T (c + 1) 1 = false ∧ Domino.vert 0 c ∉ T.doms ∧ Domino.vert 1 c ∉ T.doms) ∧
    (crossRow T c 1 = false → Domino.vert 0 c ∉ T.doms → Domino.vert 1 c ∉ T.doms →
      crossRow T (c + 1) 1 = true) := by
  have hcov0 := cover_indicator_sum T (mem_rectBoard.mpr ⟨by omega, hc⟩ : (0, c) ∈ rectBoard 3 (2 * k))
  have hcov1 := cover_indicator_sum T (mem_rectBoard.mpr ⟨by omega, hc⟩ : (1, c) ∈ rectBoard 3 (2 * k))
  have hcov2 := cover_indicator_sum T (mem_rectBoard.mpr ⟨by omega, hc⟩ : (2, c) ∈ rectBoard 3 (2 * k))
  have hv2_not : Domino.vert 2 c ∉ T.doms := by
    intro hmem
    have hB := T.subset_board _ hmem (by simp [Domino.cells] : (3, c) ∈ _)
    rw [mem_rectBoard] at hB; omega
  have hv2_zero : hasV T 2 c = 0 := by unfold hasV; simp [hv2_not]
  have hHL_eq : ∀ r, hasHLeft T r c = if crossRow T c r then 1 else 0 := by
    intro r
    cases c with
    | zero => simp [hasHLeft, crossRow]
    | succ c' => simp [hasHLeft, hasH, crossRow]
  have hHR_eq : ∀ r, hasH T r c = if crossRow T (c + 1) r then 1 else 0 := by
    intro r; simp [hasH, crossRow]
  have hVB0 : hasVBelow T 0 c = 0 := rfl
  have hVB1 : hasVBelow T 1 c = hasV T 0 c := rfl
  have hVB2 : hasVBelow T 2 c = hasV T 1 c := rfl
  rw [hHR_eq 0, hHL_eq 0, hVB0] at hcov0
  rw [hHR_eq 1, hHL_eq 1, hVB1] at hcov1
  rw [hHR_eq 2, hHL_eq 2, hVB2, hv2_zero] at hcov2
  unfold hasV at hcov0 hcov1 hcov2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; rw [h0] at hcov0
    cases hR0 : crossRow T (c + 1) 0 <;> by_cases hv0 : Domino.vert 0 c ∈ T.doms <;> simp_all
  · intro h0; rw [h0] at hcov0
    cases hR0 : crossRow T (c + 1) 0 <;> by_cases hv0 : Domino.vert 0 c ∈ T.doms <;> simp_all
  · intro h2; rw [h2] at hcov2
    cases hR2 : crossRow T (c + 1) 2 <;> by_cases hv1 : Domino.vert 1 c ∈ T.doms <;> simp_all
  · intro h2; rw [h2] at hcov2
    cases hR2 : crossRow T (c + 1) 2 <;> by_cases hv1 : Domino.vert 1 c ∈ T.doms <;> simp_all
  · intro hv0
    cases hL1 : crossRow T c 1 <;> cases hR1 : crossRow T (c + 1) 1 <;>
      by_cases hv1 : Domino.vert 1 c ∈ T.doms <;> simp_all
  · intro hv1
    cases hL1 : crossRow T c 1 <;> cases hR1 : crossRow T (c + 1) 1 <;>
      by_cases hv0 : Domino.vert 0 c ∈ T.doms <;> simp_all
  · intro hL1
    cases hR1 : crossRow T (c + 1) 1 <;>
      by_cases hv0 : Domino.vert 0 c ∈ T.doms <;>
      by_cases hv1 : Domino.vert 1 c ∈ T.doms <;> simp_all
  · intro hL1 hv0 hv1
    cases hR1 : crossRow T (c + 1) 1 <;> simp_all

/-- Exact 6-state automaton classifying crossing patterns at every vertical line `x ≤ 2 * k`. -/
theorem crossPat_allowed {k : ℕ} (T : Tiling (rectBoard 3 (2 * k))) :
    ∀ x ≤ 2 * k,
      if x % 2 = 0 then
        crossPat T x = (false, false, false) ∨
        crossPat T x = (false, true, true) ∨
        crossPat T x = (true, true, false)
      else
        crossPat T x = (true, true, true) ∨
        crossPat T x = (true, false, false) ∨
        crossPat T x = (false, false, true) := by
  intro x hx
  induction x with
  | zero => simp [crossPat_zero]
  | succ c ih =>
    have hc : c < 2 * k := by omega
    have hIH := ih (by omega)
    rcases col_transition T hc with ⟨h0t, h0f, h2t, h2f, hv0, hv1, h1t, h1f⟩
    by_cases hev : c % 2 = 0
    · have hodd : (c + 1) % 2 ≠ 0 := by omega
      simp only [hev, ↓reduceIte] at hIH
      simp only [hodd, ↓reduceIte]
      rcases hIH with hFFF | hFTT | hTTF
      · simp only [crossPat, Prod.mk.injEq] at hFFF
        rcases hFFF with ⟨hL0, hL1, hL2⟩
        rcases h0f hL0 with ⟨hR0, hnv0⟩ | ⟨hR0, hv0m⟩
        · rcases h2f hL2 with ⟨hR2, hnv1⟩ | ⟨hR2, hv1m⟩
          · have hR1 := h1f hL1 hnv0 hnv1
            left; simp [crossPat, hR0, hR1, hR2]
          · have ⟨_, hR1, _⟩ := hv1 hv1m
            right; left; simp [crossPat, hR0, hR1, hR2]
        · have ⟨_, hR1, hnv1⟩ := hv0 hv0m
          rcases h2f hL2 with ⟨hR2, _⟩ | ⟨_, hv1m⟩
          · right; right; simp [crossPat, hR0, hR1, hR2]
          · exact absurd hv1m hnv1
      · simp only [crossPat, Prod.mk.injEq] at hFTT
        rcases hFTT with ⟨hL0, hL1, hL2⟩
        have ⟨hR1, hnv0, hnv1⟩ := h1t hL1
        have ⟨hR2, _⟩ := h2t hL2
        rcases h0f hL0 with ⟨hR0, _⟩ | ⟨_, hv0m⟩
        · right; left; simp [crossPat, hR0, hR1, hR2]
        · exact absurd hv0m hnv0
      · simp only [crossPat, Prod.mk.injEq] at hTTF
        rcases hTTF with ⟨hL0, hL1, hL2⟩
        have ⟨hR0, _⟩ := h0t hL0
        have ⟨hR1, hnv0, hnv1⟩ := h1t hL1
        rcases h2f hL2 with ⟨hR2, _⟩ | ⟨_, hv1m⟩
        · right; right; simp [crossPat, hR0, hR1, hR2]
        · exact absurd hv1m hnv1
    · have hev1 : (c + 1) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte] at hIH
      simp only [hev1, ↓reduceIte]
      rcases hIH with hTTT | hTFF | hFFT
      · simp only [crossPat, Prod.mk.injEq] at hTTT
        rcases hTTT with ⟨hL0, hL1, hL2⟩
        have ⟨hR0, _⟩ := h0t hL0
        have ⟨hR1, _, _⟩ := h1t hL1
        have ⟨hR2, _⟩ := h2t hL2
        left; simp [crossPat, hR0, hR1, hR2]
      · simp only [crossPat, Prod.mk.injEq] at hTFF
        rcases hTFF with ⟨hL0, hL1, hL2⟩
        have ⟨hR0, hnv0⟩ := h0t hL0
        rcases h2f hL2 with ⟨hR2, hnv1⟩ | ⟨hR2, hv1m⟩
        · have hR1 := h1f hL1 hnv0 hnv1
          right; left; simp [crossPat, hR0, hR1, hR2]
        · have ⟨_, hR1, _⟩ := hv1 hv1m
          left; simp [crossPat, hR0, hR1, hR2]
      · simp only [crossPat, Prod.mk.injEq] at hFFT
        rcases hFFT with ⟨hL0, hL1, hL2⟩
        have ⟨hR2, hnv1⟩ := h2t hL2
        rcases h0f hL0 with ⟨hR0, hnv0⟩ | ⟨hR0, hv0m⟩
        · have hR1 := h1f hL1 hnv0 hnv1
          right; right; simp [crossPat, hR0, hR1, hR2]
        · have ⟨_, hR1, _⟩ := hv0 hv0m
          left; simp [crossPat, hR0, hR1, hR2]

def evenPatToTri : Bool × Bool × Bool → Tri
  | (true, true, false) => .pos
  | (false, true, true) => .neg
  | _ => .zero

def oddPatToTri : Bool × Bool × Bool → Tri
  | (false, false, true) => .pos
  | (true, false, false) => .neg
  | _ => .zero

def triToEvenPat : Tri → Bool × Bool × Bool
  | .neg => (false, true, true)
  | .zero => (false, false, false)
  | .pos => (true, true, false)

def triToOddPat : Tri → Bool × Bool × Bool
  | .neg => (true, false, false)
  | .zero => (true, true, true)
  | .pos => (false, false, true)

/-- Forward map `T ↦ v(T) ∈ L_k` (Theorem 1(a)). -/
def tilingToVec {k : ℕ} (T : Tiling (rectBoard 3 (2 * k))) : Width3Vec k where
  val := fun p =>
    if p.val % 2 = 0 then
      oddPatToTri (crossPat T (p.val + 1))
    else
      evenPatToTri (crossPat T (p.val + 1))
  bond := by
    intro i hi hne
    have h1par : (2 * i + 1) % 2 ≠ 0 := by omega
    have h0par : (2 * i) % 2 = 0 := by omega
    have h2par : (2 * i + 2) % 2 = 0 := by omega
    simp only [h1par, h0par, h2par, ↓reduceIte] at hne ⊢
    have hL := crossPat_allowed T (2 * i + 1) (by omega)
    have hM := crossPat_allowed T (2 * i + 2) (by omega)
    have hR := crossPat_allowed T (2 * i + 3) (by omega)
    have hp1 : (2 * i + 1) % 2 ≠ 0 := by omega
    have hp2 : (2 * i + 2) % 2 = 0 := by omega
    have hp3 : (2 * i + 3) % 2 ≠ 0 := by omega
    simp only [hp1, ↓reduceIte] at hL
    simp only [hp2, ↓reduceIte] at hM
    simp only [hp3, ↓reduceIte] at hR
    rcases col_transition T (show 2 * i + 1 < 2 * k by omega) with
      ⟨a0t, _, a2t, _, _, _, a1t, _⟩
    rcases col_transition T (show 2 * i + 2 < 2 * k by omega) with
      ⟨b0t, _, b2t, _, _, _, b1t, _⟩
    rcases hM with hFFF | hFTT | hTTF
    · rw [hFFF] at hne; exact absurd rfl hne
    · rw [hFTT]
      simp only [evenPatToTri]
      have hM1 : crossRow T (2 * i + 2) 1 = true := by
        simpa [crossPat] using congrArg (fun x => x.2.1) hFTT
      have hM2 : crossRow T (2 * i + 2) 2 = true := by
        simpa [crossPat] using congrArg (fun x => x.2.2) hFTT
      have hL_eq : crossPat T (2 * i + 1) = (true, false, false) := by
        rcases hL with h | h | h
        · have hL1 : crossRow T (2 * i + 1) 1 = true := by
            simpa [crossPat] using congrArg (fun x => x.2.1) h
          have := (a1t hL1).1; rw [this] at hM1; cases hM1
        · exact h
        · have hL2 : crossRow T (2 * i + 1) 2 = true := by
            simpa [crossPat] using congrArg (fun x => x.2.2) h
          have := (a2t hL2).1; rw [this] at hM2; cases hM2
      have hR_eq : crossPat T (2 * i + 3) = (true, false, false) := by
        rcases hR with h | h | h
        · have hR1 : crossRow T (2 * i + 3) 1 = true := by
            simpa [crossPat] using congrArg (fun x => x.2.1) h
          have := (b1t hM1).1; rw [this] at hR1; cases hR1
        · exact h
        · have hR2 : crossRow T (2 * i + 3) 2 = true := by
            simpa [crossPat] using congrArg (fun x => x.2.2) h
          have := (b2t hM2).1; rw [this] at hR2; cases hR2
      rw [hL_eq, hR_eq]; exact ⟨rfl, rfl⟩
    · rw [hTTF]
      simp only [evenPatToTri]
      have hM0 : crossRow T (2 * i + 2) 0 = true := by
        simpa [crossPat] using congrArg Prod.fst hTTF
      have hL_eq : crossPat T (2 * i + 1) = (false, false, true) := by
        rcases hL with h | h | h
        · have hL0 : crossRow T (2 * i + 1) 0 = true := by
            simpa [crossPat] using congrArg Prod.fst h
          have := (a0t hL0).1; rw [this] at hM0; cases hM0
        · have hL0 : crossRow T (2 * i + 1) 0 = true := by
            simpa [crossPat] using congrArg Prod.fst h
          have := (a0t hL0).1; rw [this] at hM0; cases hM0
        · exact h
      have hR_eq : crossPat T (2 * i + 3) = (false, false, true) := by
        rcases hR with h | h | h
        · have hR0 : crossRow T (2 * i + 3) 0 = true := by
            simpa [crossPat] using congrArg Prod.fst h
          have := (b0t hM0).1; rw [this] at hR0; cases hR0
        · have hR0 : crossRow T (2 * i + 3) 0 = true := by
            simpa [crossPat] using congrArg Prod.fst h
          have := (b0t hM0).1; rw [this] at hR0; cases hR0
        · exact h
      rw [hL_eq, hR_eq]; exact ⟨rfl, rfl⟩

/-- Crossing pattern of `v ∈ Width3Vec k` at every vertical grid line `x` (`0 ≤ x ≤ 2k`). -/
def vecCrossPat {k : ℕ} (v : Width3Vec k) (x : ℕ) : Bool × Bool × Bool :=
  if h : 1 ≤ x ∧ x ≤ 2 * k - 1 then
    if x % 2 = 1 then
      triToOddPat (v.val ⟨x - 1, by omega⟩)
    else
      triToEvenPat (v.val ⟨x - 1, by omega⟩)
  else
    (false, false, false)

theorem crossPat_eq_vecCrossPat {k : ℕ} (T : Tiling (rectBoard 3 (2 * k))) (x : ℕ) (hx : x ≤ 2 * k) :
    crossPat T x = vecCrossPat (tilingToVec T) x := by
  unfold vecCrossPat
  by_cases h0 : x = 0
  · subst h0; simp [crossPat_zero]
  · by_cases hend : x = 2 * k
    · subst hend
      have hnot : ¬ (1 ≤ 2 * k ∧ 2 * k ≤ 2 * k - 1) := by omega
      simp only [hnot, ↓reduceDIte, crossPat_end]
    · have hin : 1 ≤ x ∧ x ≤ 2 * k - 1 := by omega
      simp only [hin, and_self, ↓reduceDIte]
      have hall := crossPat_allowed T x hx
      by_cases hodd : x % 2 = 1
      · have hev_sub : (x - 1) % 2 = 0 := by omega
        have hx_not0 : x % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte, tilingToVec, hev_sub]
        have hx1 : x - 1 + 1 = x := by omega
        rw [hx1]
        simp only [hx_not0, ↓reduceIte] at hall
        rcases hall with h | h | h <;> rw [h] <;> rfl
      · have hodd_sub : (x - 1) % 2 ≠ 0 := by omega
        have hx0 : x % 2 = 0 := by omega
        simp only [hodd, ↓reduceIte, tilingToVec, hodd_sub]
        have hx1 : x - 1 + 1 = x := by omega
        rw [hx1]
        simp only [hx0, ↓reduceIte] at hall
        rcases hall with h | h | h <;> rw [h] <;> rfl

/-- Extract the `r`-th bit (`r ∈ {0, 1, 2}`) of a 3-bit pattern. -/
def patBit (p : Bool × Bool × Bool) : ℕ → Bool
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2
  | _ => false

/-- Decidable membership predicate for the dominoes of `vecToTiling v`. -/
def vecDomPred {k : ℕ} (v : Width3Vec k) : Domino → Prop
  | Domino.horiz r c =>
      r < 3 ∧ c + 1 < 2 * k ∧ patBit (vecCrossPat v (c + 1)) r = true
  | Domino.vert r c =>
      c < 2 * k ∧
      ((r = 0 ∧ patBit (vecCrossPat v c) 0 = false ∧ patBit (vecCrossPat v (c + 1)) 0 = false) ∨
       (r = 1 ∧ patBit (vecCrossPat v c) 2 = false ∧ patBit (vecCrossPat v (c + 1)) 2 = false))

instance instDecidableVecDomPred {k : ℕ} (v : Width3Vec k) (d : Domino) :
    Decidable (vecDomPred v d) := by
  cases d <;> unfold vecDomPred <;> infer_instance

/-- Every domino in `T : Tiling (rectBoard 3 (2 * k))` is uniquely characterized by `vecDomPred (tilingToVec T)`. -/
theorem mem_doms_iff_vecDomPred {k : ℕ} (T : Tiling (rectBoard 3 (2 * k))) (d : Domino) :
    d ∈ T.doms ↔ vecDomPred (tilingToVec T) d := by
  cases d with
  | horiz r c =>
    unfold vecDomPred
    constructor
    · intro hmem
      have h0 := T.subset_board _ hmem (by simp [Domino.cells] : (r, c) ∈ _)
      have h1 := T.subset_board _ hmem (by simp [Domino.cells] : (r, c + 1) ∈ _)
      rw [mem_rectBoard] at h0 h1
      refine ⟨h0.1, h1.2, ?_⟩
      rw [← crossPat_eq_vecCrossPat T (c + 1) (by omega)]
      have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [patBit, crossPat, crossRow, hmem]
    · rintro ⟨hr, hc, hbit⟩
      rw [← crossPat_eq_vecCrossPat T (c + 1) (by omega)] at hbit
      have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simpa [patBit, crossPat, crossRow] using hbit
  | vert r c =>
    unfold vecDomPred
    constructor
    · intro hmem
      have h0 := T.subset_board _ hmem (by simp [Domino.cells] : (r, c) ∈ _)
      have h1 := T.subset_board _ hmem (by simp [Domino.cells] : (r + 1, c) ∈ _)
      rw [mem_rectBoard] at h0 h1
      refine ⟨h0.2, ?_⟩
      rw [← crossPat_eq_vecCrossPat T c (by omega),
          ← crossPat_eq_vecCrossPat T (c + 1) (by omega)]
      rcases col_transition T h0.2 with ⟨h0t, h0f, h2t, h2f, _, _, _, _⟩
      have hr : r = 0 ∨ r = 1 := by omega
      rcases hr with rfl | rfl
      · left
        have hL0 : crossRow T c 0 = false := by
          cases h : crossRow T c 0
          · rfl
          · exact absurd hmem (h0t h).2
        have hR0 : crossRow T (c + 1) 0 = false := by
          rcases h0f hL0 with ⟨_, hnv⟩ | ⟨hR, _⟩
          · exact absurd hmem hnv
          · exact hR
        exact ⟨rfl, hL0, hR0⟩
      · right
        have hL2 : crossRow T c 2 = false := by
          cases h : crossRow T c 2
          · rfl
          · exact absurd hmem (h2t h).2
        have hR2 : crossRow T (c + 1) 2 = false := by
          rcases h2f hL2 with ⟨_, hnv⟩ | ⟨hR, _⟩
          · exact absurd hmem hnv
          · exact hR
        exact ⟨rfl, hL2, hR2⟩
    · rintro ⟨hc, ⟨rfl, hL0, hR0⟩ | ⟨rfl, hL2, hR2⟩⟩
      · rw [← crossPat_eq_vecCrossPat T c (by omega)] at hL0
        rw [← crossPat_eq_vecCrossPat T (c + 1) (by omega)] at hR0
        simp only [patBit, crossPat] at hL0 hR0
        rcases col_transition T hc with ⟨_, h0f, _, _, _, _, _, _⟩
        rcases h0f hL0 with ⟨hR, _⟩ | ⟨_, hv0⟩
        · rw [hR] at hR0; cases hR0
        · exact hv0
      · rw [← crossPat_eq_vecCrossPat T c (by omega)] at hL2
        rw [← crossPat_eq_vecCrossPat T (c + 1) (by omega)] at hR2
        simp only [patBit, crossPat] at hL2 hR2
        rcases col_transition T hc with ⟨_, _, _, h2f, _, _, _, _⟩
        rcases h2f hL2 with ⟨hR, _⟩ | ⟨_, hv1⟩
        · rw [hR] at hR2; cases hR2
        · exact hv1

/-- Injectivity of `tilingToVec`. -/
theorem tilingToVec_injective {k : ℕ} : Function.Injective (@tilingToVec k) := by
  intro T₁ T₂ hEq
  ext d
  rw [mem_doms_iff_vecDomPred T₁ d, mem_doms_iff_vecDomPred T₂ d, hEq]

/-- Explicit domino set reconstructed from `v ∈ Width3Vec k`. -/
def vecDoms {k : ℕ} (v : Width3Vec k) : Finset Domino :=
  (allDominoes (rectBoard 3 (2 * k))).filter (vecDomPred v)

theorem mem_vecDoms_iff {k : ℕ} (v : Width3Vec k) (d : Domino) :
    d ∈ vecDoms v ↔ vecDomPred v d := by
  unfold vecDoms
  rw [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨mem_allDominoes_of_subset ?_, h⟩⟩
  cases d with
  | horiz r c =>
    rcases h with ⟨hr, hc, _⟩
    intro ⟨x, y⟩ hp; rw [Domino.mem_cells_horiz] at hp; rw [mem_rectBoard]; omega
  | vert r c =>
    rcases h with ⟨hc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
    · intro ⟨x, y⟩ hp; rw [Domino.mem_cells_vert] at hp; rw [mem_rectBoard]; omega

/-- Adjacent crossing patterns of `vecCrossPat v` across any column `c < 2 * k`. -/
theorem vecCrossPat_valid_col {k : ℕ} (v : Width3Vec k) {c : ℕ} (hc : c < 2 * k) :
    let L := vecCrossPat v c
    let R := vecCrossPat v (c + 1)
    (L = (false, false, false) ∧ (R = (true, true, true) ∨ R = (true, false, false) ∨ R = (false, false, true))) ∨
    (L = (true, true, true) ∧ R = (false, false, false)) ∨
    (L = (true, false, false) ∧ (R = (false, false, false) ∨ R = (false, true, true))) ∨
    (L = (false, false, true) ∧ (R = (false, false, false) ∨ R = (true, true, false))) ∨
    (L = (false, true, true) ∧ R = (true, false, false)) ∨
    (L = (true, true, false) ∧ R = (false, false, true)) := by
  dsimp only
  by_cases hev : c % 2 = 0
  · obtain ⟨i, rfl⟩ : ∃ i, c = 2 * i := ⟨c / 2, by omega⟩
    have hR : vecCrossPat v (2 * i + 1) = triToOddPat (v.val ⟨2 * i, by omega⟩) := by
      unfold vecCrossPat
      have h1 : 1 ≤ 2 * i + 1 ∧ 2 * i + 1 ≤ 2 * k - 1 := by omega
      have hodd : (2 * i + 1) % 2 = 1 := by omega
      simp [h1, hodd]
    cases i with
    | zero =>
      have hL : vecCrossPat v 0 = (false, false, false) := by unfold vecCrossPat; simp
      rw [hL, hR]
      left; refine ⟨rfl, ?_⟩
      cases v.val ⟨0, by omega⟩ <;> simp [triToOddPat]
    | succ i' =>
      have hL : vecCrossPat v (2 * (i' + 1)) = triToEvenPat (v.val ⟨2 * i' + 1, by omega⟩) := by
        unfold vecCrossPat
        have h1 : 1 ≤ 2 * (i' + 1) ∧ 2 * (i' + 1) ≤ 2 * k - 1 := by omega
        have hev2 : (2 * (i' + 1)) % 2 ≠ 1 := by omega
        have hsub : 2 * (i' + 1) - 1 = 2 * i' + 1 := by omega
        simp only [h1, and_self, ↓reduceDIte, hev2, ↓reduceIte, hsub]
      rw [hL, hR]
      have hi'2 : 2 * i' + 2 < 2 * k - 1 := by omega
      cases hval : v.val ⟨2 * i' + 1, by omega⟩ with
      | zero =>
        left; refine ⟨rfl, ?_⟩
        cases v.val ⟨2 * (i' + 1), by omega⟩ <;> simp [triToOddPat]
      | neg =>
        have hbd := (v.bond i' hi'2 (by simp [hval])).2
        have hidx : (⟨2 * (i' + 1), by omega⟩ : Fin (2 * k - 1)) = ⟨2 * i' + 2, hi'2⟩ := by
          ext; dsimp only; omega
        rw [hidx, hbd, hval]
        right; right; right; right; left; exact ⟨rfl, rfl⟩
      | pos =>
        have hbd := (v.bond i' hi'2 (by simp [hval])).2
        have hidx : (⟨2 * (i' + 1), by omega⟩ : Fin (2 * k - 1)) = ⟨2 * i' + 2, hi'2⟩ := by
          ext; dsimp only; omega
        rw [hidx, hbd, hval]
        right; right; right; right; right; exact ⟨rfl, rfl⟩
  · obtain ⟨i, rfl⟩ : ∃ i, c = 2 * i + 1 := ⟨c / 2, by omega⟩
    have hL : vecCrossPat v (2 * i + 1) = triToOddPat (v.val ⟨2 * i, by omega⟩) := by
      unfold vecCrossPat
      have h1 : 1 ≤ 2 * i + 1 ∧ 2 * i + 1 ≤ 2 * k - 1 := by omega
      have hodd : (2 * i + 1) % 2 = 1 := by omega
      simp [h1, hodd]
    by_cases hlast : 2 * i + 2 = 2 * k
    · have hR : vecCrossPat v (2 * i + 1 + 1) = (false, false, false) := by
        unfold vecCrossPat
        have hnot : ¬ (1 ≤ 2 * i + 1 + 1 ∧ 2 * i + 1 + 1 ≤ 2 * k - 1) := by omega
        simp only [hnot, ↓reduceDIte]
      rw [hL, hR]
      cases v.val ⟨2 * i, by omega⟩ with
      | zero => right; left; exact ⟨rfl, rfl⟩
      | neg => right; right; left; exact ⟨rfl, Or.inl rfl⟩
      | pos => right; right; right; left; exact ⟨rfl, Or.inl rfl⟩
    · have hi2 : 2 * i + 2 < 2 * k - 1 := by omega
      have hR : vecCrossPat v (2 * i + 1 + 1) = triToEvenPat (v.val ⟨2 * i + 1, by omega⟩) := by
        unfold vecCrossPat
        have h1 : 1 ≤ 2 * i + 1 + 1 ∧ 2 * i + 1 + 1 ≤ 2 * k - 1 := by omega
        have hev2 : (2 * i + 1 + 1) % 2 ≠ 1 := by omega
        simp only [h1, and_self, ↓reduceDIte, hev2, ↓reduceIte, Nat.add_sub_cancel]
      rw [hL, hR]
      cases hval : v.val ⟨2 * i + 1, by omega⟩ with
      | zero =>
        cases v.val ⟨2 * i, by omega⟩ with
        | zero => right; left; exact ⟨rfl, rfl⟩
        | neg => right; right; left; exact ⟨rfl, Or.inl rfl⟩
        | pos => right; right; right; left; exact ⟨rfl, Or.inl rfl⟩
      | neg =>
        have hbd := (v.bond i hi2 (by simp [hval])).1
        rw [hbd, hval]
        right; right; left; exact ⟨rfl, Or.inr rfl⟩
      | pos =>
        have hbd := (v.bond i hi2 (by simp [hval])).1
        rw [hbd, hval]
        right; right; right; left; exact ⟨rfl, Or.inr rfl⟩

/-- Inverse map `v ∈ L_k ↦ T(v) : Tiling (rectBoard 3 (2 * k))` (Theorem 1(a)). -/
def vecToTiling {k : ℕ} (v : Width3Vec k) : Tiling (rectBoard 3 (2 * k)) where
  doms := vecDoms v
  subset_board := by
    intro d hd
    have hcond := (mem_vecDoms_iff v d).mp hd
    cases d with
    | horiz r c =>
      rcases hcond with ⟨hr, hc, _⟩
      intro ⟨x, y⟩ hp; rw [Domino.mem_cells_horiz] at hp; rw [mem_rectBoard]; omega
    | vert r c =>
      rcases hcond with ⟨hc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
      · intro ⟨x, y⟩ hp; rw [Domino.mem_cells_vert] at hp; rw [mem_rectBoard]; omega
  pairwise_disjoint := by
    have huniq_cell : ∀ d₁ ∈ vecDoms v, ∀ d₂ ∈ vecDoms v, ∀ p : ℕ × ℕ,
        p ∈ d₁.cells → p ∈ d₂.cells → d₁ = d₂ := by
      intro d₁ hd₁ d₂ hd₂ ⟨r, c⟩ hp1 hp2
      have hc1 := (mem_vecDoms_iff v d₁).mp hd₁
      have hrcB : r < 3 ∧ c < 2 * k := by
        cases d₁ with
        | horiz r₁ c₁ =>
          rw [Domino.mem_cells_horiz] at hp1; unfold vecDomPred at hc1; omega
        | vert r₁ c₁ =>
          rw [Domino.mem_cells_vert] at hp1; unfold vecDomPred at hc1
          rcases hc1 with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> omega
      have hcol := vecCrossPat_valid_col v hrcB.2
      have hchar : ∀ d ∈ vecDoms v, (r, c) ∈ d.cells →
          (d = Domino.horiz r c ∧ patBit (vecCrossPat v (c + 1)) r = true) ∨
          (c ≥ 1 ∧ d = Domino.horiz r (c - 1) ∧ patBit (vecCrossPat v c) r = true) ∨
          (r ≤ 1 ∧ d = Domino.vert 0 c ∧
            patBit (vecCrossPat v c) 0 = false ∧ patBit (vecCrossPat v (c + 1)) 0 = false) ∨
          (1 ≤ r ∧ d = Domino.vert 1 c ∧
            patBit (vecCrossPat v c) 2 = false ∧ patBit (vecCrossPat v (c + 1)) 2 = false) := by
        intro d hd hpd
        have hcd := (mem_vecDoms_iff v d).mp hd
        cases d with
        | horiz r' c' =>
          dsimp only [vecDomPred] at hcd
          rw [Domino.mem_cells_horiz] at hpd
          rcases hpd with ⟨rfl, rfl⟩ | ⟨rfl, heq⟩
          · exact Or.inl ⟨rfl, hcd.2.2⟩
          · have hc' : c' = c - 1 := by omega
            have hge : c ≥ 1 := by omega
            have hc1' : c' + 1 = c := by omega
            rw [hc1'] at hcd
            exact Or.inr (Or.inl ⟨hge, by rw [hc'], hcd.2.2⟩)
        | vert r' c' =>
          dsimp only [vecDomPred] at hcd
          rw [Domino.mem_cells_vert] at hpd
          rcases hcd with ⟨_, ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩⟩
          · rcases hpd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl, h0, h1⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl, h0, h1⟩))
          · rcases hpd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr (Or.inr ⟨by omega, rfl, h0, h1⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨by omega, rfl, h0, h1⟩))
      have ha := hchar d₁ hd₁ hp1
      have hb := hchar d₂ hd₂ hp2
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr_cases with rfl | rfl | rfl <;>
        rcases hcol with ⟨hL, hR | hR | hR⟩ | ⟨hL, hR⟩ | ⟨hL, hR | hR⟩ |
          ⟨hL, hR | hR⟩ | ⟨hL, hR⟩ | ⟨hL, hR⟩ <;>
        simp only [hL, hR, patBit] at ha hb <;>
        rcases ha with ⟨rfl, h1⟩ | ⟨_, rfl, h1⟩ | ⟨_, rfl, h1, h2⟩ | ⟨_, rfl, h1, h2⟩ <;>
        rcases hb with ⟨rfl, h3⟩ | ⟨_, rfl, h3⟩ | ⟨_, rfl, h3, h4⟩ | ⟨_, rfl, h3, h4⟩ <;>
        first | rfl | contradiction
    intro d₁ hd₁ d₂ hd₂ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    exact hne (huniq_cell d₁ hd₁ d₂ hd₂ p hp1 hp2)
  biUnion_eq := by
    ext ⟨r, c⟩
    rw [Finset.mem_biUnion, mem_rectBoard]
    constructor
    · rintro ⟨d, hd, hpd⟩
      have hcond := (mem_vecDoms_iff v d).mp hd
      cases d with
      | horiz r' c' =>
        unfold vecDomPred at hcond; rw [Domino.mem_cells_horiz] at hpd; omega
      | vert r' c' =>
        unfold vecDomPred at hcond; rw [Domino.mem_cells_vert] at hpd
        rcases hcond with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> omega
    · rintro ⟨hr, hc⟩
      have hcol := vecCrossPat_valid_col v hc
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      have hmem_h : ∀ r' c', r' < 3 → c' + 1 < 2 * k →
          patBit (vecCrossPat v (c' + 1)) r' = true → Domino.horiz r' c' ∈ vecDoms v :=
        fun r' c' hr' hc' hbit => (mem_vecDoms_iff v _).mpr ⟨hr', hc', hbit⟩
      have hmem_v0 : ∀ c', c' < 2 * k →
          patBit (vecCrossPat v c') 0 = false → patBit (vecCrossPat v (c' + 1)) 0 = false →
          Domino.vert 0 c' ∈ vecDoms v :=
        fun c' hc' hL0 hR0 => (mem_vecDoms_iff v _).mpr ⟨hc', Or.inl ⟨rfl, hL0, hR0⟩⟩
      have hmem_v1 : ∀ c', c' < 2 * k →
          patBit (vecCrossPat v c') 2 = false → patBit (vecCrossPat v (c' + 1)) 2 = false →
          Domino.vert 1 c' ∈ vecDoms v :=
        fun c' hc' hL2 hR2 => (mem_vecDoms_iff v _).mpr ⟨hc', Or.inr ⟨rfl, hL2, hR2⟩⟩
      have hbounds : ∀ x, vecCrossPat v x ≠ (false, false, false) → 1 ≤ x ∧ x ≤ 2 * k - 1 := by
        intro x hne
        by_contra hnot
        apply hne
        unfold vecCrossPat
        simp only [hnot, ↓reduceDIte]
      rcases hr_cases with rfl | rfl | rfl <;>
        rcases hcol with ⟨hL, hR | hR | hR⟩ | ⟨hL, hR⟩ | ⟨hL, hR | hR⟩ |
          ⟨hL, hR | hR⟩ | ⟨hL, hR⟩ | ⟨hL, hR⟩
      · exact ⟨Domino.horiz 0 c, hmem_h 0 c (by omega) (by have := hbounds (c + 1) (by rw [hR]; decide); omega) (by rw [hR]; rfl), by simp [Domino.cells]⟩
      · exact ⟨Domino.horiz 0 c, hmem_h 0 c (by omega) (by have := hbounds (c + 1) (by rw [hR]; decide); omega) (by rw [hR]; rfl), by simp [Domino.cells]⟩
      · exact ⟨Domino.vert 0 c, hmem_v0 c hc (by rw [hL]; rfl) (by rw [hR]; rfl), by simp [Domino.cells]⟩
      · have hbc := hbounds c (by rw [hL]; decide)
        exact ⟨Domino.horiz 0 (c - 1), hmem_h 0 (c - 1) (by omega) (by omega) (by rw [show c - 1 + 1 = c by omega, hL]; rfl), by simp [Domino.cells, show c - 1 + 1 = c by omega]⟩
      · have hbc := hbounds c (by rw [hL]; decide)
        exact ⟨Domino.horiz 0 (c - 1), hmem_h 0 (c - 1) (by omega) (by omega) (by rw [show c - 1 + 1 = c by omega, hL]; rfl), by simp [Domino.cells, show c - 1 + 1 = c by omega]⟩
      · have hbc := hbounds c (by rw [hL]; decide)
        exact ⟨Domino.horiz 0 (c - 1), hmem_h 0 (c - 1) (by omega) (by omega) (by rw [show c - 1 + 1 = c by omega, hL]; rfl), by simp [Domino.cells, show c - 1 + 1 = c by omega]⟩
      · exact ⟨Domino.vert 0 c, hmem_v0 c hc (by rw [hL]; rfl) (by rw [hR]; rfl), by simp [Domino.cells]⟩
      · exact ⟨Domino.horiz 0 c, hmem_h 0 c (by omega) (by have := hbounds (c + 1) (by rw [hR]; decide); omega) (by rw [hR]; rfl), by simp [Domino.cells]⟩
      · exact ⟨Domino.horiz 0 c, hmem_h 0 c (by omega) (by have := hbounds (c + 1) (by rw [hR]; decide); omega) (by rw [hR]; rfl), by simp [Domino.cells]⟩
      · have hbc := hbounds c (by rw [hL]; decide)
        exact ⟨Domino.horiz 0 (c - 1), hmem_h 0 (c - 1) (by omega) (by omega) (by rw [show c - 1 + 1 = c by omega, hL]; rfl), by simp [Domino.cells, show c - 1 + 1 = c by omega]⟩
      · exact ⟨Domino.horiz 1 c, hmem_h 1 c (by omega) (by have := hbounds (c + 1) (by rw [hR]; decide); omega) (by rw [hR]; rfl), by simp [Domino.cells]⟩
      · exact ⟨Domino.vert 1 c, hmem_v1 c hc (by rw [hL]; rfl) (by rw [hR]; rfl), by simp [Domino.cells]⟩
      · exact ⟨Domino.vert 0 c, hmem_v0 c hc (by rw [hL]; rfl) (by rw [hR]; rfl), by simp [Domino.cells]⟩
      · have hbc := hbounds c (by rw [hL]; decide)
        exact ⟨Domino.horiz 1 (c - 1), hmem_h 1 (c - 1) (by omega) (by omega) (by rw [show c - 1 + 1 = c by omega, hL]; rfl), by simp [Domino.cells, show c - 1 + 1 = c by omega]⟩
      · exact ⟨Domino.vert 1 c, hmem_v1 c hc (by rw [hL]; rfl) (by rw [hR]; rfl), by simp [Domino.cells]⟩
      · exact ⟨Domino.horiz 1 c, hmem_h 1 c (by omega) (by have := hbounds (c + 1) (by rw [hR]; decide); omega) (by rw [hR]; rfl), by simp [Domino.cells]⟩
      · exact ⟨Domino.vert 0 c, hmem_v0 c hc (by rw [hL]; rfl) (by rw [hR]; rfl), by simp [Domino.cells]⟩
      · exact ⟨Domino.horiz 1 c, hmem_h 1 c (by omega) (by have := hbounds (c + 1) (by rw [hR]; decide); omega) (by rw [hR]; rfl), by simp [Domino.cells]⟩
      · have hbc := hbounds c (by rw [hL]; decide)
        exact ⟨Domino.horiz 1 (c - 1), hmem_h 1 (c - 1) (by omega) (by omega) (by rw [show c - 1 + 1 = c by omega, hL]; rfl), by simp [Domino.cells, show c - 1 + 1 = c by omega]⟩
      · have hbc := hbounds c (by rw [hL]; decide)
        exact ⟨Domino.horiz 1 (c - 1), hmem_h 1 (c - 1) (by omega) (by omega) (by rw [show c - 1 + 1 = c by omega, hL]; rfl), by simp [Domino.cells, show c - 1 + 1 = c by omega]⟩
      · exact ⟨Domino.horiz 2 c, hmem_h 2 c (by omega) (by have := hbounds (c + 1) (by rw [hR]; decide); omega) (by rw [hR]; rfl), by simp [Domino.cells]⟩
      · exact ⟨Domino.vert 1 c, hmem_v1 c hc (by rw [hL]; rfl) (by rw [hR]; rfl), by simp [Domino.cells]⟩
      · exact ⟨Domino.horiz 2 c, hmem_h 2 c (by omega) (by have := hbounds (c + 1) (by rw [hR]; decide); omega) (by rw [hR]; rfl), by simp [Domino.cells]⟩
      · have hbc := hbounds c (by rw [hL]; decide)
        exact ⟨Domino.horiz 2 (c - 1), hmem_h 2 (c - 1) (by omega) (by omega) (by rw [show c - 1 + 1 = c by omega, hL]; rfl), by simp [Domino.cells, show c - 1 + 1 = c by omega]⟩
      · exact ⟨Domino.vert 1 c, hmem_v1 c hc (by rw [hL]; rfl) (by rw [hR]; rfl), by simp [Domino.cells]⟩
      · exact ⟨Domino.horiz 2 c, hmem_h 2 c (by omega) (by have := hbounds (c + 1) (by rw [hR]; decide); omega) (by rw [hR]; rfl), by simp [Domino.cells]⟩
      · have hbc := hbounds c (by rw [hL]; decide)
        exact ⟨Domino.horiz 2 (c - 1), hmem_h 2 (c - 1) (by omega) (by omega) (by rw [show c - 1 + 1 = c by omega, hL]; rfl), by simp [Domino.cells, show c - 1 + 1 = c by omega]⟩
      · have hbc := hbounds c (by rw [hL]; decide)
        exact ⟨Domino.horiz 2 (c - 1), hmem_h 2 (c - 1) (by omega) (by omega) (by rw [show c - 1 + 1 = c by omega, hL]; rfl), by simp [Domino.cells, show c - 1 + 1 = c by omega]⟩
      · have hbc := hbounds c (by rw [hL]; decide)
        exact ⟨Domino.horiz 2 (c - 1), hmem_h 2 (c - 1) (by omega) (by omega) (by rw [show c - 1 + 1 = c by omega, hL]; rfl), by simp [Domino.cells, show c - 1 + 1 = c by omega]⟩
      · exact ⟨Domino.horiz 2 c, hmem_h 2 c (by omega) (by have := hbounds (c + 1) (by rw [hR]; decide); omega) (by rw [hR]; rfl), by simp [Domino.cells]⟩

theorem vecToTiling_tilingToVec {k : ℕ} (T : Tiling (rectBoard 3 (2 * k))) :
    vecToTiling (tilingToVec T) = T := by
  ext d
  change d ∈ vecDoms (tilingToVec T) ↔ d ∈ T.doms
  rw [mem_vecDoms_iff, mem_doms_iff_vecDomPred]

theorem tilingToVec_vecToTiling {k : ℕ} (v : Width3Vec k) :
    tilingToVec (vecToTiling v) = v := by
  ext p
  have hcross : ∀ r < 3, crossRow (vecToTiling v) (p.val + 1) r = patBit (vecCrossPat v (p.val + 1)) r := by
    intro r hr
    change decide (Domino.horiz r p.val ∈ vecDoms v) = patBit (vecCrossPat v (p.val + 1)) r
    simp only [mem_vecDoms_iff, vecDomPred, hr, show p.val + 1 < 2 * k by omega, true_and]
    cases patBit (vecCrossPat v (p.val + 1)) r <;> rfl
  have hpat : crossPat (vecToTiling v) (p.val + 1) = vecCrossPat v (p.val + 1) := by
    unfold crossPat
    rw [hcross 0 (by omega), hcross 1 (by omega), hcross 2 (by omega)]
    cases vecCrossPat v (p.val + 1) with | mk a bc => cases bc; rfl
  change (if p.val % 2 = 0 then oddPatToTri (crossPat (vecToTiling v) (p.val + 1))
          else evenPatToTri (crossPat (vecToTiling v) (p.val + 1))) = v.val p
  rw [hpat]
  unfold vecCrossPat
  have hin : 1 ≤ p.val + 1 ∧ p.val + 1 ≤ 2 * k - 1 := by omega
  simp only [hin, and_self, ↓reduceDIte, Nat.add_sub_cancel]
  by_cases hpar : p.val % 2 = 0
  · have hodd : (p.val + 1) % 2 = 1 := by omega
    simp only [hpar, hodd, ↓reduceIte]
    cases v.val p <;> rfl
  · have hev : (p.val + 1) % 2 ≠ 1 := by omega
    simp only [hpar, hev, ↓reduceIte]
    cases v.val p <;> rfl

/-- **Phase 4 Theorem 1(a)**: Exact bijection between domino tilings of the `3 × 2k` board
and vectors of `Width3Vec k` (`L_k`). -/
def tilingEquivWidth3Vec (k : ℕ) : Tiling (rectBoard 3 (2 * k)) ≃ Width3Vec k where
  toFun := tilingToVec
  invFun := vecToTiling
  left_inv := vecToTiling_tilingToVec
  right_inv := tilingToVec_vecToTiling

/-- Helper for Theorem 1(b) converse: comparing `vecDomPred` across two vectors that agree
everywhere except at vertical line `p + 1`. -/
private theorem doms_sdiff_union_of_pat_change {k : ℕ}
    (T₁ T₂ : Tiling (rectBoard 3 (2 * k))) (p : Fin (2 * k - 1))
    (hpat_other : ∀ x, x ≠ p.val + 1 →
      vecCrossPat (tilingToVec T₂) x = vecCrossPat (tilingToVec T₁) x)
    (L R M₁ M₂ : Bool × Bool × Bool)
    (hL1 : vecCrossPat (tilingToVec T₁) p.val = L)
    (hR1 : vecCrossPat (tilingToVec T₁) (p.val + 2) = R)
    (hM1 : vecCrossPat (tilingToVec T₁) (p.val + 1) = M₁)
    (hM2 : vecCrossPat (tilingToVec T₂) (p.val + 1) = M₂)
    (P Q : Finset Domino)
    (hhoriz : ∀ r < 3,
      (patBit M₂ r = true) ↔
        ((patBit M₁ r = true ∧ Domino.horiz r p.val ∉ P) ∨ Domino.horiz r p.val ∈ Q))
    (hvertL : ∀ r < 2,
      (if r = 0 then patBit L 0 = false ∧ patBit M₂ 0 = false
       else patBit L 2 = false ∧ patBit M₂ 2 = false) ↔
        (((if r = 0 then patBit L 0 = false ∧ patBit M₁ 0 = false
           else patBit L 2 = false ∧ patBit M₁ 2 = false) ∧ Domino.vert r p.val ∉ P) ∨
         Domino.vert r p.val ∈ Q))
    (hvertR : ∀ r < 2,
      (if r = 0 then patBit M₂ 0 = false ∧ patBit R 0 = false
       else patBit M₂ 2 = false ∧ patBit R 2 = false) ↔
        (((if r = 0 then patBit M₁ 0 = false ∧ patBit R 0 = false
           else patBit M₁ 2 = false ∧ patBit R 2 = false) ∧ Domino.vert r (p.val + 1) ∉ P) ∨
         Domino.vert r (p.val + 1) ∈ Q))
    (hP_only : ∀ d ∈ P, (∃ r < 3, d = Domino.horiz r p.val) ∨
        (∃ r < 2, d = Domino.vert r p.val ∨ d = Domino.vert r (p.val + 1)))
    (hQ_only : ∀ d ∈ Q, (∃ r < 3, d = Domino.horiz r p.val) ∨
        (∃ r < 2, d = Domino.vert r p.val ∨ d = Domino.vert r (p.val + 1))) :
    T₂.doms = (T₁.doms \ P) ∪ Q := by
  have hL2 : vecCrossPat (tilingToVec T₂) p.val = L := by
    rw [hpat_other p.val (by omega), hL1]
  have hR2 : vecCrossPat (tilingToVec T₂) (p.val + 2) = R := by
    rw [hpat_other (p.val + 2) (by omega), hR1]
  have hp1_lt : p.val + 1 < 2 * k := by omega
  have hp_lt : p.val < 2 * k := by omega
  ext d
  rw [Finset.mem_union, Finset.mem_sdiff, mem_doms_iff_vecDomPred T₂ d,
    mem_doms_iff_vecDomPred T₁ d]
  cases d with
  | horiz r c =>
    dsimp only [vecDomPred]
    by_cases hc : c = p.val
    · subst hc
      by_cases hr : r < 3
      · simp only [hr, hp1_lt, true_and, hM1, hM2]
        exact hhoriz r hr
      · have hnotP : Domino.horiz r p.val ∉ P := fun hm => by
          rcases hP_only _ hm with ⟨r', hr', heq⟩ | ⟨r', _, heq | heq⟩
          · injection heq with hr_eq _; exact hr (hr_eq ▸ hr')
          · cases heq
          · cases heq
        have hnotQ : Domino.horiz r p.val ∉ Q := fun hm => by
          rcases hQ_only _ hm with ⟨r', hr', heq⟩ | ⟨r', _, heq | heq⟩
          · injection heq with hr_eq _; exact hr (hr_eq ▸ hr')
          · cases heq
          · cases heq
        simp [hr, hnotP, hnotQ]
    · have hnotP : Domino.horiz r c ∉ P := fun hm => by
        rcases hP_only _ hm with ⟨_, _, heq⟩ | ⟨_, _, heq | heq⟩
        · injection heq with _ hc_eq; exact hc hc_eq
        · cases heq
        · cases heq
      have hnotQ : Domino.horiz r c ∉ Q := fun hm => by
        rcases hQ_only _ hm with ⟨_, _, heq⟩ | ⟨_, _, heq | heq⟩
        · injection heq with _ hc_eq; exact hc hc_eq
        · cases heq
        · cases heq
      rw [hpat_other (c + 1) (by omega)]
      simp [hnotP, hnotQ]
  | vert r c =>
    dsimp only [vecDomPred]
    by_cases hc0 : c = p.val
    · subst hc0
      by_cases hr : r < 2
      · have hform : ∀ M : Bool × Bool × Bool,
            ((r = 0 ∧ patBit L 0 = false ∧ patBit M 0 = false) ∨
             (r = 1 ∧ patBit L 2 = false ∧ patBit M 2 = false)) ↔
            (if r = 0 then patBit L 0 = false ∧ patBit M 0 = false
             else patBit L 2 = false ∧ patBit M 2 = false) := by
          intro M
          have : r = 0 ∨ r = 1 := by omega
          rcases this with rfl | rfl <;> simp
        simp only [hp_lt, true_and, hL1, hL2, hM1, hM2, hform]
        exact hvertL r hr
      · have hnotP : Domino.vert r p.val ∉ P := fun hm => by
          rcases hP_only _ hm with ⟨_, _, heq⟩ | ⟨r', hr', heq | heq⟩
          · cases heq
          · injection heq with hr_eq _; exact hr (hr_eq ▸ hr')
          · injection heq with _ hc_eq; omega
        have hnotQ : Domino.vert r p.val ∉ Q := fun hm => by
          rcases hQ_only _ hm with ⟨_, _, heq⟩ | ⟨r', hr', heq | heq⟩
          · cases heq
          · injection heq with hr_eq _; exact hr (hr_eq ▸ hr')
          · injection heq with _ hc_eq; omega
        simp [show r ≠ 0 by omega, show r ≠ 1 by omega, hnotP, hnotQ]
    · by_cases hc1 : c = p.val + 1
      · subst hc1
        by_cases hr : r < 2
        · have hform : ∀ M : Bool × Bool × Bool,
              ((r = 0 ∧ patBit M 0 = false ∧ patBit R 0 = false) ∨
               (r = 1 ∧ patBit M 2 = false ∧ patBit R 2 = false)) ↔
              (if r = 0 then patBit M 0 = false ∧ patBit R 0 = false
               else patBit M 2 = false ∧ patBit R 2 = false) := by
            intro M
            have : r = 0 ∨ r = 1 := by omega
            rcases this with rfl | rfl <;> simp
          simp only [hp1_lt, true_and, hR1, hR2, hM1, hM2, hform]
          exact hvertR r hr
        · have hnotP : Domino.vert r (p.val + 1) ∉ P := fun hm => by
            rcases hP_only _ hm with ⟨_, _, heq⟩ | ⟨r', hr', heq | heq⟩
            · cases heq
            · injection heq with _ hc_eq; omega
            · injection heq with hr_eq _; exact hr (hr_eq ▸ hr')
          have hnotQ : Domino.vert r (p.val + 1) ∉ Q := fun hm => by
            rcases hQ_only _ hm with ⟨_, _, heq⟩ | ⟨r', hr', heq | heq⟩
            · cases heq
            · injection heq with _ hc_eq; omega
            · injection heq with hr_eq _; exact hr (hr_eq ▸ hr')
          simp [show r ≠ 0 by omega, show r ≠ 1 by omega, hnotP, hnotQ]
      · have hnotP : Domino.vert r c ∉ P := fun hm => by
          rcases hP_only _ hm with ⟨_, _, heq⟩ | ⟨_, _, heq | heq⟩
          · cases heq
          · injection heq with _ hc_eq; exact hc0 hc_eq
          · injection heq with _ hc_eq; exact hc1 hc_eq
        have hnotQ : Domino.vert r c ∉ Q := fun hm => by
          rcases hQ_only _ hm with ⟨_, _, heq⟩ | ⟨_, _, heq | heq⟩
          · cases heq
          · injection heq with _ hc_eq; exact hc0 hc_eq
          · injection heq with _ hc_eq; exact hc1 hc_eq
        rw [hpat_other c hc1, hpat_other (c + 1) (by omega)]
        simp [hnotP, hnotQ]

/-- **Phase 4 Theorem 1(b)**: Oriented up-flips on `rectBoard 3 (2 * k)` correspond
precisely to single-coordinate unit increases `UnitStepUp` in `L_k`. -/
theorem upFlip_iff_unitStepUp {k : ℕ} (T₁ T₂ : Tiling (rectBoard 3 (2 * k))) :
    UpFlip (rectBoard 3 (2 * k)) T₁ T₂ ↔
      Width3Vec.UnitStepUp (tilingToVec T₁) (tilingToVec T₂) := by
  constructor
  · rintro ⟨r, c, hrc⟩
    have hr_lt : r < 2 := by
      unfold UpFlipAt at hrc
      split_ifs at hrc with hb
      · have h1 := T₁.subset_board _ (hrc.1 (by simp [hPair] : Domino.horiz (r + 1) c ∈ _))
          (by simp [Domino.cells] : (r + 1, c) ∈ _)
        rw [mem_rectBoard] at h1; omega
      · have h1 := T₁.subset_board _ (hrc.1 (by simp [vPair] : Domino.vert r c ∈ _))
          (by simp [Domino.cells] : (r + 1, c) ∈ _)
        rw [mem_rectBoard] at h1; omega
    have hc_lt : c < 2 * k - 1 := by
      unfold UpFlipAt at hrc
      split_ifs at hrc with hb
      · have h1 := T₁.subset_board _ (hrc.1 (by simp [hPair] : Domino.horiz r c ∈ _))
          (by simp [Domino.cells] : (r, c + 1) ∈ _)
        rw [mem_rectBoard] at h1; omega
      · have h1 := T₁.subset_board _ (hrc.1 (by simp [vPair] : Domino.vert r (c + 1) ∈ _))
          (by simp [Domino.cells] : (r, c + 1) ∈ _)
        rw [mem_rectBoard] at h1; omega
    refine ⟨⟨c, hc_lt⟩, ?_, ?_⟩
    · have hchange : ∀ q_r, q_r ≠ r ∧ q_r ≠ r + 1 →
          crossRow T₂ (c + 1) q_r = crossRow T₁ (c + 1) q_r := by
        intro q_r hne
        change decide (Domino.horiz q_r c ∈ T₂.doms) = decide (Domino.horiz q_r c ∈ T₁.doms)
        unfold UpFlipAt at hrc
        split_ifs at hrc <;> (rw [hrc.2]; simp [hPair, vPair, hne.1, hne.2])
      unfold UpFlipAt at hrc
      have hr_cases : r = 0 ∨ r = 1 := by omega
      have hpar : c % 2 = 0 ∨ c % 2 = 1 := by omega
      rcases hr_cases with rfl | rfl <;> rcases hpar with hc0 | hc1
      · have hblue : isBlue 0 c = true := (isBlue_iff 0 c).mpr (by omega)
        simp only [hblue, ↓reduceIte] at hrc
        have hh0 : Domino.horiz 0 c ∈ T₁.doms := hrc.1 (by simp [hPair])
        have hh1 : Domino.horiz 1 c ∈ T₁.doms := hrc.1 (by simp [hPair])
        have hpat1 := crossPat_allowed T₁ (c + 1) (by omega)
        have hodd : (c + 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte] at hpat1
        have hL0 : crossRow T₁ (c + 1) 0 = true := by simp [crossRow, hh0]
        have hL1 : crossRow T₁ (c + 1) 1 = true := by simp [crossRow, hh1]
        have hpat1_eq : crossPat T₁ (c + 1) = (true, true, true) := by
          rcases hpat1 with h | h | h
          · exact h
          · have := congrArg (fun x => x.2.1) h; simp [crossPat, hL1] at this
          · have := congrArg Prod.fst h; simp [crossPat, hL0] at this
        have hL2 : crossRow T₁ (c + 1) 2 = true := by
          simpa [crossPat] using congrArg (fun x => x.2.2) hpat1_eq
        have hR2 : crossRow T₂ (c + 1) 2 = true := by rw [hchange 2 (by omega), hL2]
        have hR0 : crossRow T₂ (c + 1) 0 = false := by
          change decide (Domino.horiz 0 c ∈ T₂.doms) = false
          rw [hrc.2]; simp [hPair, vPair]
        have hR1 : crossRow T₂ (c + 1) 1 = false := by
          change decide (Domino.horiz 1 c ∈ T₂.doms) = false
          rw [hrc.2]; simp [hPair, vPair]
        have hpat2_eq : crossPat T₂ (c + 1) = (false, false, true) := by
          simp [crossPat, hR0, hR1, hR2]
        simp [tilingToVec, hc0, hpat1_eq, hpat2_eq, oddPatToTri, Tri.toInt]
      · have hwhite : isBlue 0 c = false := (isBlue_false_iff 0 c).mpr (by omega)
        simp only [hwhite, Bool.false_eq_true, ↓reduceIte] at hrc
        have hv0 : Domino.vert 0 c ∈ T₁.doms := hrc.1 (by simp [vPair])
        have hR0 : crossRow T₂ (c + 1) 0 = true := by
          change decide (Domino.horiz 0 c ∈ T₂.doms) = true
          rw [hrc.2]; simp [hPair]
        have hpat2 := crossPat_allowed T₂ (c + 1) (by omega)
        have hev : (c + 1) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte] at hpat2
        have hpat2_eq : crossPat T₂ (c + 1) = (true, true, false) := by
          rcases hpat2 with h | h | h
          · have := congrArg Prod.fst h; simp [crossPat, hR0] at this
          · have := congrArg Prod.fst h; simp [crossPat, hR0] at this
          · exact h
        have hR2 : crossRow T₂ (c + 1) 2 = false := by
          simpa [crossPat] using congrArg (fun x => x.2.2) hpat2_eq
        have hL2 : crossRow T₁ (c + 1) 2 = false := by rw [← hchange 2 (by omega), hR2]
        have hL0 : crossRow T₁ (c + 1) 0 = false := by
          change decide (Domino.horiz 0 c ∈ T₁.doms) = false
          have hnot : Domino.horiz 0 c ∉ T₁.doms := fun hm => by
            have := T₁.eq_of_mem_cells hm hv0 (by simp [Domino.cells] : (0, c) ∈ _) (by simp [Domino.cells])
            cases this
          simp [hnot]
        have hL1 : crossRow T₁ (c + 1) 1 = false := by
          change decide (Domino.horiz 1 c ∈ T₁.doms) = false
          have hnot : Domino.horiz 1 c ∉ T₁.doms := fun hm => by
            have := T₁.eq_of_mem_cells hm hv0 (by simp [Domino.cells] : (1, c) ∈ _) (by simp [Domino.cells])
            cases this
          simp [hnot]
        have hpat1_eq : crossPat T₁ (c + 1) = (false, false, false) := by
          simp [crossPat, hL0, hL1, hL2]
        have hne0 : c % 2 ≠ 0 := by omega
        simp [tilingToVec, hne0, hpat1_eq, hpat2_eq, evenPatToTri, Tri.toInt]
      · have hwhite : isBlue 1 c = false := (isBlue_false_iff 1 c).mpr (by omega)
        simp only [hwhite, Bool.false_eq_true, ↓reduceIte] at hrc
        have hv1 : Domino.vert 1 c ∈ T₁.doms := hrc.1 (by simp [vPair])
        have hR1 : crossRow T₂ (c + 1) 1 = true := by
          change decide (Domino.horiz 1 c ∈ T₂.doms) = true
          rw [hrc.2]; simp [hPair]
        have hpat2 := crossPat_allowed T₂ (c + 1) (by omega)
        have hodd : (c + 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte] at hpat2
        have hpat2_eq : crossPat T₂ (c + 1) = (true, true, true) := by
          rcases hpat2 with h | h | h
          · exact h
          · have := congrArg (fun x => x.2.1) h; simp [crossPat, hR1] at this
          · have := congrArg (fun x => x.2.1) h; simp [crossPat, hR1] at this
        have hR0 : crossRow T₂ (c + 1) 0 = true := by
          simpa [crossPat] using congrArg Prod.fst hpat2_eq
        have hL0 : crossRow T₁ (c + 1) 0 = true := by rw [← hchange 0 (by omega), hR0]
        have hL1 : crossRow T₁ (c + 1) 1 = false := by
          change decide (Domino.horiz 1 c ∈ T₁.doms) = false
          have hnot : Domino.horiz 1 c ∉ T₁.doms := fun hm => by
            have := T₁.eq_of_mem_cells hm hv1 (by simp [Domino.cells] : (1, c) ∈ _) (by simp [Domino.cells])
            cases this
          simp [hnot]
        have hL2 : crossRow T₁ (c + 1) 2 = false := by
          change decide (Domino.horiz 2 c ∈ T₁.doms) = false
          have hnot : Domino.horiz 2 c ∉ T₁.doms := fun hm => by
            have := T₁.eq_of_mem_cells hm hv1 (by simp [Domino.cells] : (2, c) ∈ _) (by simp [Domino.cells])
            cases this
          simp [hnot]
        have hpat1_eq : crossPat T₁ (c + 1) = (true, false, false) := by
          simp [crossPat, hL0, hL1, hL2]
        simp [tilingToVec, hc0, hpat1_eq, hpat2_eq, oddPatToTri, Tri.toInt]
      · have hblue : isBlue 1 c = true := (isBlue_iff 1 c).mpr (by omega)
        simp only [hblue, ↓reduceIte] at hrc
        have hh1 : Domino.horiz 1 c ∈ T₁.doms := hrc.1 (by simp [hPair])
        have hh2 : Domino.horiz 2 c ∈ T₁.doms := hrc.1 (by simp [hPair])
        have hpat1 := crossPat_allowed T₁ (c + 1) (by omega)
        have hev : (c + 1) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte] at hpat1
        have hL1 : crossRow T₁ (c + 1) 1 = true := by simp [crossRow, hh1]
        have hL2 : crossRow T₁ (c + 1) 2 = true := by simp [crossRow, hh2]
        have hpat1_eq : crossPat T₁ (c + 1) = (false, true, true) := by
          rcases hpat1 with h | h | h
          · have := congrArg (fun x => x.2.1) h; simp [crossPat, hL1] at this
          · exact h
          · have := congrArg (fun x => x.2.2) h; simp [crossPat, hL2] at this
        have hL0 : crossRow T₁ (c + 1) 0 = false := by
          simpa [crossPat] using congrArg Prod.fst hpat1_eq
        have hR0 : crossRow T₂ (c + 1) 0 = false := by rw [hchange 0 (by omega), hL0]
        have hR1 : crossRow T₂ (c + 1) 1 = false := by
          change decide (Domino.horiz 1 c ∈ T₂.doms) = false
          rw [hrc.2]; simp [hPair, vPair]
        have hR2 : crossRow T₂ (c + 1) 2 = false := by
          change decide (Domino.horiz 2 c ∈ T₂.doms) = false
          rw [hrc.2]; simp [hPair, vPair]
        have hpat2_eq : crossPat T₂ (c + 1) = (false, false, false) := by
          simp [crossPat, hR0, hR1, hR2]
        have hne0 : c % 2 ≠ 0 := by omega
        simp [tilingToVec, hne0, hpat1_eq, hpat2_eq, evenPatToTri, Tri.toInt]
    · intro q hq
      have hne_val : q.val ≠ c := fun h => hq (Fin.ext h)
      have hcr : ∀ r', crossRow T₂ (q.val + 1) r' = crossRow T₁ (q.val + 1) r' := by
        intro r'
        change decide (Domino.horiz r' q.val ∈ T₂.doms) = decide (Domino.horiz r' q.val ∈ T₁.doms)
        unfold UpFlipAt at hrc
        split_ifs at hrc <;> (rw [hrc.2]; simp [hPair, vPair, hne_val])
      have hcp : crossPat T₂ (q.val + 1) = crossPat T₁ (q.val + 1) := by
        simp [crossPat, hcr]
      simp [tilingToVec, hcp]
  · rintro ⟨p, hp, hother⟩
    have hpat_other : ∀ x, x ≠ p.val + 1 →
        vecCrossPat (tilingToVec T₂) x = vecCrossPat (tilingToVec T₁) x := by
      intro x hx
      unfold vecCrossPat
      split_ifs with h1 h2
      · have hne : (⟨x - 1, by omega⟩ : Fin (2 * k - 1)) ≠ p := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        rw [hother _ hne]
      · have hne : (⟨x - 1, by omega⟩ : Fin (2 * k - 1)) ≠ p := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        rw [hother _ hne]
      · rfl
    have hv12 : ((tilingToVec T₁).val p = .neg ∧ (tilingToVec T₂).val p = .zero) ∨
        ((tilingToVec T₁).val p = .zero ∧ (tilingToVec T₂).val p = .pos) := by
      cases h1 : (tilingToVec T₁).val p <;> cases h2 : (tilingToVec T₂).val p <;>
        simp [h1, h2, Tri.toInt] at hp ⊢
    -- Helper: `hPair` / `vPair` only contain dominoes at column `p.val` or `p.val + 1`
    have hhPair_only : ∀ r < 2, ∀ d ∈ hPair r p.val,
        (∃ r' < 3, d = Domino.horiz r' p.val) ∨
        (∃ r' < 2, d = Domino.vert r' p.val ∨ d = Domino.vert r' (p.val + 1)) := by
      intro r hr d hd
      simp only [hPair, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Or.inl ⟨r, by omega, rfl⟩
      · exact Or.inl ⟨r + 1, by omega, rfl⟩
    have hvPair_only : ∀ r < 2, ∀ d ∈ vPair r p.val,
        (∃ r' < 3, d = Domino.horiz r' p.val) ∨
        (∃ r' < 2, d = Domino.vert r' p.val ∨ d = Domino.vert r' (p.val + 1)) := by
      intro r hr d hd
      simp only [vPair, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Or.inr ⟨r, hr, Or.inl rfl⟩
      · exact Or.inr ⟨r, hr, Or.inr rfl⟩
    by_cases hpar : p.val % 2 = 0
    · -- Even `p = 2 * i`: adjacent even lines `p` and `p + 2` are both `(F, F, F)`.
      have hL_zero : vecCrossPat (tilingToVec T₁) p.val = (false, false, false) := by
        unfold vecCrossPat
        split_ifs with h1 h2
        · exfalso; omega
        · obtain ⟨j, hj⟩ : ∃ j, p.val = 2 * j + 2 := ⟨p.val / 2 - 1, by omega⟩
          have hj2 : 2 * j + 2 < 2 * k - 1 := by omega
          have hidx1 : (⟨p.val - 1, by omega⟩ : Fin (2 * k - 1)) = ⟨2 * j + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hidx2 : (⟨2 * j + 2, hj2⟩ : Fin (2 * k - 1)) = p := Fin.ext hj.symm
          have hbond0 : (tilingToVec T₁).val ⟨2 * j + 1, by omega⟩ = .zero := by
            by_contra hne
            rcases hv12 with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
            · have hne_p : (⟨2 * j + 1, by omega⟩ : Fin (2 * k - 1)) ≠ p := by
                intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
              have hne2 : (tilingToVec T₂).val ⟨2 * j + 1, by omega⟩ ≠ .zero := by
                rw [hother _ hne_p]; exact hne
              have hb := ((tilingToVec T₂).bond j hj2 hne2).2
              rw [hidx2, hv2] at hb; exact hne2 hb.symm
            · have hb := ((tilingToVec T₁).bond j hj2 hne).2
              rw [hidx2, hv1] at hb; exact hne hb.symm
          rw [hidx1, hbond0]; rfl
        · rfl
      have hR_zero : vecCrossPat (tilingToVec T₁) (p.val + 2) = (false, false, false) := by
        unfold vecCrossPat
        split_ifs with h1 h2
        · exfalso; omega
        · obtain ⟨j, hj⟩ : ∃ j, p.val = 2 * j := ⟨p.val / 2, by omega⟩
          have hj2 : 2 * j + 2 < 2 * k - 1 := by omega
          have hidx1 : (⟨p.val + 2 - 1, by omega⟩ : Fin (2 * k - 1)) = ⟨2 * j + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hidx0 : (⟨2 * j, by omega⟩ : Fin (2 * k - 1)) = p := Fin.ext hj.symm
          have hbond0 : (tilingToVec T₁).val ⟨2 * j + 1, by omega⟩ = .zero := by
            by_contra hne
            rcases hv12 with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
            · have hne_p : (⟨2 * j + 1, by omega⟩ : Fin (2 * k - 1)) ≠ p := by
                intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
              have hne2 : (tilingToVec T₂).val ⟨2 * j + 1, by omega⟩ ≠ .zero := by
                rw [hother _ hne_p]; exact hne
              have hb := ((tilingToVec T₂).bond j hj2 hne2).1
              rw [hidx0, hv2] at hb; exact hne2 hb.symm
            · have hb := ((tilingToVec T₁).bond j hj2 hne).1
              rw [hidx0, hv1] at hb; exact hne hb.symm
          rw [hidx1, hbond0]; rfl
        · rfl
      have hM1 : vecCrossPat (tilingToVec T₁) (p.val + 1) = triToOddPat ((tilingToVec T₁).val p) := by
        unfold vecCrossPat
        have h1 : 1 ≤ p.val + 1 ∧ p.val + 1 ≤ 2 * k - 1 := by omega
        have hodd : (p.val + 1) % 2 = 1 := by omega
        simp only [h1, and_self, ↓reduceDIte, hodd, ↓reduceIte, Nat.add_sub_cancel]
      have hM2 : vecCrossPat (tilingToVec T₂) (p.val + 1) = triToOddPat ((tilingToVec T₂).val p) := by
        unfold vecCrossPat
        have h1 : 1 ≤ p.val + 1 ∧ p.val + 1 ≤ 2 * k - 1 := by omega
        have hodd : (p.val + 1) % 2 = 1 := by omega
        simp only [h1, and_self, ↓reduceDIte, hodd, ↓reduceIte, Nat.add_sub_cancel]
      rcases hv12 with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
      · rw [hv1] at hM1; rw [hv2] at hM2
        refine ⟨1, p.val, ?_⟩
        unfold UpFlipAt
        have hwhite : isBlue 1 p.val = false := (isBlue_false_iff 1 p.val).mpr (by omega)
        simp only [hwhite, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro d hd
          rw [mem_doms_iff_vecDomPred T₁ d]
          simp only [vPair, Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl
          · exact ⟨by omega, Or.inr ⟨rfl, by rw [hL_zero]; rfl, by rw [hM1]; rfl⟩⟩
          · exact ⟨by omega, Or.inr ⟨rfl, by rw [hM1]; rfl, by rw [hR_zero]; rfl⟩⟩
        · exact doms_sdiff_union_of_pat_change T₁ T₂ p hpat_other
            (false, false, false) (false, false, false) (true, false, false) (true, true, true)
            hL_zero hR_zero hM1 hM2 (vPair 1 p.val) (hPair 1 p.val)
            (fun r hr => by have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
                            rcases this with rfl | rfl | rfl <;> simp [patBit, vPair, hPair])
            (fun r hr => by have : r = 0 ∨ r = 1 := by omega
                            rcases this with rfl | rfl <;> simp [patBit, vPair, hPair])
            (fun r hr => by have : r = 0 ∨ r = 1 := by omega
                            rcases this with rfl | rfl <;> simp [patBit, vPair, hPair])
            (hvPair_only 1 (by omega)) (hhPair_only 1 (by omega))
      · rw [hv1] at hM1; rw [hv2] at hM2
        refine ⟨0, p.val, ?_⟩
        unfold UpFlipAt
        have hblue : isBlue 0 p.val = true := (isBlue_iff 0 p.val).mpr (by omega)
        simp only [hblue, ↓reduceIte]
        constructor
        · intro d hd
          rw [mem_doms_iff_vecDomPred T₁ d]
          simp only [hPair, Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl
          · exact ⟨by omega, by omega, by rw [hM1]; rfl⟩
          · exact ⟨by omega, by omega, by rw [hM1]; rfl⟩
        · exact doms_sdiff_union_of_pat_change T₁ T₂ p hpat_other
            (false, false, false) (false, false, false) (true, true, true) (false, false, true)
            hL_zero hR_zero hM1 hM2 (hPair 0 p.val) (vPair 0 p.val)
            (fun r hr => by have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
                            rcases this with rfl | rfl | rfl <;> simp [patBit, vPair, hPair])
            (fun r hr => by have : r = 0 ∨ r = 1 := by omega
                            rcases this with rfl | rfl <;> simp [patBit, vPair, hPair])
            (fun r hr => by have : r = 0 ∨ r = 1 := by omega
                            rcases this with rfl | rfl <;> simp [patBit, vPair, hPair])
            (hhPair_only 0 (by omega)) (hvPair_only 0 (by omega))
    · -- Odd `p = 2 * i + 1`
      obtain ⟨i, hi_eq⟩ : ∃ i, p.val = 2 * i + 1 := ⟨p.val / 2, by omega⟩
      have hi2 : 2 * i + 2 < 2 * k - 1 := by omega
      have hidxp : (⟨2 * i + 1, by omega⟩ : Fin (2 * k - 1)) = p := Fin.ext hi_eq.symm
      have hM1 : vecCrossPat (tilingToVec T₁) (p.val + 1) = triToEvenPat ((tilingToVec T₁).val p) := by
        unfold vecCrossPat
        have h1 : 1 ≤ p.val + 1 ∧ p.val + 1 ≤ 2 * k - 1 := by omega
        have hev : (p.val + 1) % 2 ≠ 1 := by omega
        simp only [h1, and_self, ↓reduceDIte, hev, ↓reduceIte, Nat.add_sub_cancel]
      have hM2 : vecCrossPat (tilingToVec T₂) (p.val + 1) = triToEvenPat ((tilingToVec T₂).val p) := by
        unfold vecCrossPat
        have h1 : 1 ≤ p.val + 1 ∧ p.val + 1 ≤ 2 * k - 1 := by omega
        have hev : (p.val + 1) % 2 ≠ 1 := by omega
        simp only [h1, and_self, ↓reduceDIte, hev, ↓reduceIte, Nat.add_sub_cancel]
      rcases hv12 with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
      · have hne1 : (tilingToVec T₁).val ⟨2 * i + 1, by omega⟩ ≠ .zero := by
          rw [hidxp, hv1]; decide
        have hb1 := (tilingToVec T₁).bond i hi2 hne1
        have hL1 : vecCrossPat (tilingToVec T₁) p.val = (true, false, false) := by
          unfold vecCrossPat
          have h1 : 1 ≤ p.val ∧ p.val ≤ 2 * k - 1 := by omega
          have hodd : p.val % 2 = 1 := by omega
          simp only [h1, and_self, ↓reduceDIte, hodd, ↓reduceIte]
          have hidx : (⟨p.val - 1, by omega⟩ : Fin (2 * k - 1)) = ⟨2 * i, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx, hb1.1, hidxp, hv1]; rfl
        have hR1 : vecCrossPat (tilingToVec T₁) (p.val + 2) = (true, false, false) := by
          unfold vecCrossPat
          have h1 : 1 ≤ p.val + 2 ∧ p.val + 2 ≤ 2 * k - 1 := by omega
          have hodd : (p.val + 2) % 2 = 1 := by omega
          simp only [h1, and_self, ↓reduceDIte, hodd, ↓reduceIte]
          have hidx : (⟨p.val + 2 - 1, by omega⟩ : Fin (2 * k - 1)) = ⟨2 * i + 2, hi2⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx, hb1.2, hidxp, hv1]; rfl
        rw [hv1] at hM1; rw [hv2] at hM2
        refine ⟨1, p.val, ?_⟩
        unfold UpFlipAt
        have hblue : isBlue 1 p.val = true := (isBlue_iff 1 p.val).mpr (by omega)
        simp only [hblue, ↓reduceIte]
        constructor
        · intro d hd
          rw [mem_doms_iff_vecDomPred T₁ d]
          simp only [hPair, Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl
          · exact ⟨by omega, by omega, by rw [hM1]; rfl⟩
          · exact ⟨by omega, by omega, by rw [hM1]; rfl⟩
        · exact doms_sdiff_union_of_pat_change T₁ T₂ p hpat_other
            (true, false, false) (true, false, false) (false, true, true) (false, false, false)
            hL1 hR1 hM1 hM2 (hPair 1 p.val) (vPair 1 p.val)
            (fun r hr => by have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
                            rcases this with rfl | rfl | rfl <;> simp [patBit, vPair, hPair])
            (fun r hr => by have : r = 0 ∨ r = 1 := by omega
                            rcases this with rfl | rfl <;> simp [patBit, vPair, hPair])
            (fun r hr => by have : r = 0 ∨ r = 1 := by omega
                            rcases this with rfl | rfl <;> simp [patBit, vPair, hPair])
            (hhPair_only 1 (by omega)) (hvPair_only 1 (by omega))
      · have hne2 : (tilingToVec T₂).val ⟨2 * i + 1, by omega⟩ ≠ .zero := by
          rw [hidxp, hv2]; decide
        have hb2 := (tilingToVec T₂).bond i hi2 hne2
        have hL2 : vecCrossPat (tilingToVec T₂) p.val = (false, false, true) := by
          unfold vecCrossPat
          have h1 : 1 ≤ p.val ∧ p.val ≤ 2 * k - 1 := by omega
          have hodd : p.val % 2 = 1 := by omega
          simp only [h1, and_self, ↓reduceDIte, hodd, ↓reduceIte]
          have hidx : (⟨p.val - 1, by omega⟩ : Fin (2 * k - 1)) = ⟨2 * i, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx, hb2.1, hidxp, hv2]; rfl
        have hR2 : vecCrossPat (tilingToVec T₂) (p.val + 2) = (false, false, true) := by
          unfold vecCrossPat
          have h1 : 1 ≤ p.val + 2 ∧ p.val + 2 ≤ 2 * k - 1 := by omega
          have hodd : (p.val + 2) % 2 = 1 := by omega
          simp only [h1, and_self, ↓reduceDIte, hodd, ↓reduceIte]
          have hidx : (⟨p.val + 2 - 1, by omega⟩ : Fin (2 * k - 1)) = ⟨2 * i + 2, hi2⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx, hb2.2, hidxp, hv2]; rfl
        have hL1 : vecCrossPat (tilingToVec T₁) p.val = (false, false, true) := by
          rw [← hpat_other p.val (by omega), hL2]
        have hR1 : vecCrossPat (tilingToVec T₁) (p.val + 2) = (false, false, true) := by
          rw [← hpat_other (p.val + 2) (by omega), hR2]
        rw [hv1] at hM1; rw [hv2] at hM2
        refine ⟨0, p.val, ?_⟩
        unfold UpFlipAt
        have hwhite : isBlue 0 p.val = false := (isBlue_false_iff 0 p.val).mpr (by omega)
        simp only [hwhite, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro d hd
          rw [mem_doms_iff_vecDomPred T₁ d]
          simp only [vPair, Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl
          · exact ⟨by omega, Or.inl ⟨rfl, by rw [hL1]; rfl, by rw [hM1]; rfl⟩⟩
          · exact ⟨by omega, Or.inl ⟨rfl, by rw [hM1]; rfl, by rw [hR1]; rfl⟩⟩
        · exact doms_sdiff_union_of_pat_change T₁ T₂ p hpat_other
            (false, false, true) (false, false, true) (false, false, false) (true, true, false)
            hL1 hR1 hM1 hM2 (vPair 0 p.val) (hPair 0 p.val)
            (fun r hr => by have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
                            rcases this with rfl | rfl | rfl <;> simp [patBit, vPair, hPair])
            (fun r hr => by have : r = 0 ∨ r = 1 := by omega
                            rcases this with rfl | rfl <;> simp [patBit, vPair, hPair])
            (fun r hr => by have : r = 0 ∨ r = 1 := by omega
                            rcases this with rfl | rfl <;> simp [patBit, vPair, hPair])
            (hvPair_only 0 (by omega)) (hhPair_only 0 (by omega))

/-- Lift a `StepPath` in `L_k` to an `UpFlipPath` on `rectBoard 3 (2 * k)`. -/
theorem upFlipPath_of_stepPath {k n : ℕ} {v w : Width3Vec k} (h : Width3Vec.StepPath n v w) :
    UpFlipPath (rectBoard 3 (2 * k)) n (vecToTiling v) (vecToTiling w) := by
  induction h with
  | refl => exact UpFlipPath.refl _
  | step hstep _ ih =>
    have hup : UpFlip (rectBoard 3 (2 * k)) (vecToTiling _) (vecToTiling _) :=
      (upFlip_iff_unitStepUp _ _).mpr (by simpa [tilingToVec_vecToTiling] using hstep)
    exact UpFlipPath.step hup ih

/-- The all-horizontal tiling `vecToTiling (zeroVec k)` has zero vertical dominoes (`psi = 0`). -/
theorem psi_vecToTiling_zeroVec (k : ℕ) : (vecToTiling (Width3Vec.zeroVec k)).psi = 0 := by
  unfold Tiling.psi
  refine Finset.sum_eq_zero fun d hd => ?_
  cases d with
  | horiz _ _ => rfl
  | vert r c =>
    exfalso
    have hcond := (mem_vecDoms_iff (Width3Vec.zeroVec k) (Domino.vert r c)).mp hd
    unfold vecDomPred at hcond
    have hpat : ∀ x, vecCrossPat (Width3Vec.zeroVec k) x =
        if 1 ≤ x ∧ x ≤ 2 * k - 1 ∧ x % 2 = 1 then (true, true, true) else (false, false, false) := by
      intro x
      unfold vecCrossPat Width3Vec.zeroVec
      by_cases h1 : 1 ≤ x ∧ x ≤ 2 * k - 1
      · by_cases hodd : x % 2 = 1 <;> simp [h1, hodd, triToOddPat, triToEvenPat]
      · have hnot : ¬ (1 ≤ x ∧ x ≤ 2 * k - 1 ∧ x % 2 = 1) := fun h => h1 ⟨h.1, h.2.1⟩
        simp only [h1, ↓reduceDIte, hnot, ↓reduceIte]
    rcases hcond with ⟨hc, ⟨rfl, hL, hR⟩ | ⟨rfl, hL, hR⟩⟩ <;>
    · rw [hpat c] at hL
      rw [hpat (c + 1)] at hR
      by_cases hodd : c % 2 = 1
      · have h1 : 1 ≤ c ∧ c ≤ 2 * k - 1 ∧ c % 2 = 1 := by omega
        simp [h1, patBit] at hL
      · have h1 : 1 ≤ c + 1 ∧ c + 1 ≤ 2 * k - 1 ∧ (c + 1) % 2 = 1 := by omega
        simp [h1, patBit] at hR

theorem totalHorizWeight_vecToTiling_zeroVec (k : ℕ) :
    (vecToTiling (Width3Vec.zeroVec k)).totalHorizWeight = (k : ℤ) := by
  have hpat : ∀ x, vecCrossPat (Width3Vec.zeroVec k) x =
      if 1 ≤ x ∧ x ≤ 2 * k - 1 ∧ x % 2 = 1 then (true, true, true) else (false, false, false) := by
    intro x
    unfold vecCrossPat Width3Vec.zeroVec
    by_cases h1 : 1 ≤ x ∧ x ≤ 2 * k - 1
    · by_cases hodd : x % 2 = 1 <;> simp [h1, hodd, triToOddPat, triToEvenPat]
    · have hnot : ¬ (1 ≤ x ∧ x ≤ 2 * k - 1 ∧ x % 2 = 1) := fun h => h1 ⟨h.1, h.2.1⟩
      simp only [h1, ↓reduceDIte, hnot, ↓reduceIte]
  have hdoms : (vecToTiling (Width3Vec.zeroVec k)).doms =
      (Finset.range k).biUnion fun i =>
        {Domino.horiz 0 (2 * i), Domino.horiz 1 (2 * i), Domino.horiz 2 (2 * i)} := by
    ext d
    change d ∈ vecDoms (Width3Vec.zeroVec k) ↔ _
    rw [mem_vecDoms_iff]
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    cases d with
    | vert r c =>
      unfold vecDomPred
      constructor
      · rintro ⟨hc, ⟨rfl, hL, hR⟩ | ⟨rfl, hL, hR⟩⟩ <;>
        · rw [hpat c] at hL
          rw [hpat (c + 1)] at hR
          by_cases hodd : c % 2 = 1
          · have h1 : 1 ≤ c ∧ c ≤ 2 * k - 1 ∧ c % 2 = 1 := by omega
            simp [h1, patBit] at hL
          · have h1 : 1 ≤ c + 1 ∧ c + 1 ≤ 2 * k - 1 ∧ (c + 1) % 2 = 1 := by omega
            simp [h1, patBit] at hR
      · rintro ⟨i, _, h | h | h⟩ <;> cases h
    | horiz r c =>
      unfold vecDomPred
      constructor
      · rintro ⟨hr, hc, hbit⟩
        rw [hpat (c + 1)] at hbit
        have hcond : 1 ≤ c + 1 ∧ c + 1 ≤ 2 * k - 1 ∧ (c + 1) % 2 = 1 := by
          by_contra hnot
          simp only [hnot, ↓reduceIte] at hbit
          have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
          rcases this with rfl | rfl | rfl <;> simp [patBit] at hbit
        refine ⟨c / 2, by omega, ?_⟩
        have hc2 : 2 * (c / 2) = c := by omega
        have hr_c : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hr_c with rfl | rfl | rfl <;> simp [hc2]
      · rintro ⟨i, hi, h | h | h⟩ <;> cases h <;>
        · refine ⟨by omega, by omega, ?_⟩
          rw [hpat (2 * i + 1)]
          have h1 : 1 ≤ 2 * i + 1 ∧ 2 * i + 1 ≤ 2 * k - 1 ∧ (2 * i + 1) % 2 = 1 := by omega
          simp [h1, patBit]
  unfold Tiling.totalHorizWeight
  rw [hdoms, Finset.sum_biUnion]
  · have hslice : ∀ i ∈ Finset.range k,
        ∑ d ∈ ({Domino.horiz 0 (2 * i), Domino.horiz 1 (2 * i), Domino.horiz 2 (2 * i)} : Finset Domino),
          d.horizWeight = (1 : ℤ) := by
      intro i _
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      have hb0 : isBlue 0 (2 * i) = true := (isBlue_iff 0 (2 * i)).mpr (by omega)
      have hb1 : isBlue 1 (2 * i) = false := (isBlue_false_iff 1 (2 * i)).mpr (by omega)
      have hb2 : isBlue 2 (2 * i) = true := (isBlue_iff 2 (2 * i)).mpr (by omega)
      simp [Domino.horizWeight, hb0, hb1, hb2]
    rw [Finset.sum_congr rfl hslice]
    simp
  · intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro d hd1 hd2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
    rcases hd1 with rfl | rfl | rfl <;> rcases hd2 with h | h | h <;>
      simp only [Domino.horiz.injEq] at h <;> omega

/-- **Phase 4 Theorem 1(c)–(d)**: On `rectBoard 3 (2 * k)` (`k ≥ 1`):
1. `vecToTiling (botVec k)` is the unique minimal tiling and `vecToTiling (topVec k)` is the
   unique maximal tiling at top rank `4 * k - 2`.
2. Every tiling `T` has up-flip rank `((2 * k - 1 : ℕ) + (tilingToVec T).coordSum).toNat`.
3. `T.psi = (tilingToVec T).coordSum` and `T.totalHorizWeight = k + (tilingToVec T).coordSum`. -/
theorem width3_rank_and_weights {k : ℕ} (hk : 1 ≤ k) (T : Tiling (rectBoard 3 (2 * k))) :
    IsMinimalTiling (rectBoard 3 (2 * k)) (vecToTiling (Width3Vec.botVec k)) ∧
    UpFlipPath (rectBoard 3 (2 * k)) (((2 * k - 1 : ℕ) : ℤ) + (tilingToVec T).coordSum).toNat
      (vecToTiling (Width3Vec.botVec k)) T ∧
    UpFlipPath (rectBoard 3 (2 * k)) (((2 * k - 1 : ℕ) : ℤ) - (tilingToVec T).coordSum).toNat
      T (vecToTiling (Width3Vec.topVec k)) ∧
    T.psi = (tilingToVec T).coordSum ∧
    T.totalHorizWeight = (k : ℤ) + (tilingToVec T).coordSum := by
  have hbot_min : IsMinimalTiling (rectBoard 3 (2 * k)) (vecToTiling (Width3Vec.botVec k)) := by
    intro T' hup
    have hstep := (upFlip_iff_unitStepUp T' _).mp hup
    rw [tilingToVec_vecToTiling] at hstep
    rcases hstep with ⟨p, hp, _⟩
    have hbotp : (Width3Vec.botVec k).val p = .neg := rfl
    rw [hbotp] at hp
    cases h' : (tilingToVec T').val p <;> simp [h', Tri.toInt] at hp
  have hpath_bot : UpFlipPath (rectBoard 3 (2 * k))
      (((2 * k - 1 : ℕ) : ℤ) + (tilingToVec T).coordSum).toNat
      (vecToTiling (Width3Vec.botVec k)) T := by
    have hsp := Width3Vec.exists_stepPath_of_le hk (Width3Vec.botVec_le (tilingToVec T))
    have hup := upFlipPath_of_stepPath hsp
    rw [vecToTiling_tilingToVec, Width3Vec.coordSum_botVec] at hup
    have heq : ((tilingToVec T).coordSum - -((2 * k - 1 : ℕ) : ℤ)).toNat =
        (((2 * k - 1 : ℕ) : ℤ) + (tilingToVec T).coordSum).toNat := by congr 1; ring
    exact heq ▸ hup
  have hpath_top : UpFlipPath (rectBoard 3 (2 * k))
      (((2 * k - 1 : ℕ) : ℤ) - (tilingToVec T).coordSum).toNat
      T (vecToTiling (Width3Vec.topVec k)) := by
    have hsp := Width3Vec.exists_stepPath_of_le hk (Width3Vec.le_topVec (tilingToVec T))
    have hup := upFlipPath_of_stepPath hsp
    rw [vecToTiling_tilingToVec, Width3Vec.coordSum_topVec] at hup
    exact hup
  have hpath_zero : UpFlipPath (rectBoard 3 (2 * k)) (2 * k - 1)
      (vecToTiling (Width3Vec.botVec k)) (vecToTiling (Width3Vec.zeroVec k)) := by
    have hsp := Width3Vec.exists_stepPath_of_le hk (Width3Vec.botVec_le (Width3Vec.zeroVec k))
    have hup := upFlipPath_of_stepPath hsp
    rw [Width3Vec.coordSum_botVec, Width3Vec.coordSum_zeroVec] at hup
    have heq : (0 - -((2 * k - 1 : ℕ) : ℤ)).toNat = 2 * k - 1 := by omega
    exact heq ▸ hup
  have hpsi_z := upFlipPath_psi hpath_zero
  rw [psi_vecToTiling_zeroVec] at hpsi_z
  have hpsi_T := upFlipPath_psi hpath_bot
  have hhw_z := upFlipPath_totalHorizWeight hpath_zero
  rw [totalHorizWeight_vecToTiling_zeroVec] at hhw_z
  have hhw_T := upFlipPath_totalHorizWeight hpath_bot
  have hbds := (tilingToVec T).coordSum_bounds
  refine ⟨hbot_min, hpath_bot, hpath_top, by omega, by omega⟩

/-- Exact flip-rank count on `rectBoard 3 (2 * k)` equals the cardinality of `Width3Vec k`
with `coordSum = r - (2 * k - 1)`. -/
theorem tilingRankCount_width3_eq_card {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    tilingRankCount (rectBoard 3 (2 * k)) r =
      (Finset.univ.filter fun v : Width3Vec k => v.coordSum = (r : ℤ) - ((2 * k - 1 : ℕ) : ℤ)).card := by
  classical
  have hbot_min : IsMinimalTiling (rectBoard 3 (2 * k)) (vecToTiling (Width3Vec.botVec k)) :=
    (width3_rank_and_weights hk (vecToTiling (Width3Vec.botVec k))).1
  rw [tilingRankCount_eq_card_psi (isYoungBoard_rectBoard 3 (2 * k)) hbot_min r]
  have hbot_psi : (vecToTiling (Width3Vec.botVec k)).psi = -((2 * k - 1 : ℕ) : ℤ) := by
    have h := (width3_rank_and_weights hk (vecToTiling (Width3Vec.botVec k))).2.2.2.1
    rw [tilingToVec_vecToTiling, Width3Vec.coordSum_botVec] at h
    exact h
  refine Finset.card_bij (fun T _ => tilingToVec T) ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    have hpsi := (width3_rank_and_weights hk T).2.2.2.1
    omega
  · intro T₁ _ T₂ _ hEq
    exact tilingToVec_injective hEq
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨vecToTiling v, ?_, tilingToVec_vecToTiling v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hpsi := (width3_rank_and_weights hk (vecToTiling v)).2.2.2.1
    rw [tilingToVec_vecToTiling] at hpsi
    omega

/-- Top rank of `rectBoard 3 (2 * k)` is `4 * k - 2`: all higher rank counts vanish. -/
theorem tilingRankCount_width3_eq_zero_of_gt {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : 4 * k - 2 < r) :
    tilingRankCount (rectBoard 3 (2 * k)) r = 0 := by
  rw [tilingRankCount_width3_eq_card hk r, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _
  have hb := v.coordSum_bounds
  omega

/-- Transposed width-3 rank counts (`rectBoard (2 * k) 3`) equal reversed `rectBoard 3 (2 * k)` counts. -/
theorem tilingRankCount_width3_transpose {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : r ≤ 4 * k - 2) :
    tilingRankCount (rectBoard (2 * k) 3) r =
      tilingRankCount (rectBoard 3 (2 * k)) (4 * k - 2 - r) := by
  apply tilingRankCount_rectBoard_transpose ⟨vecToTiling (Width3Vec.botVec k)⟩
  · intro T₀ hT₀
    have hbot_min := (width3_rank_and_weights hk (vecToTiling (Width3Vec.botVec k))).1
    rcases young_unique_minimal_and_graded (isYoungBoard_rectBoard 3 (2 * k)) ⟨T₀⟩ with
      ⟨T₁, _, huniq, _, _⟩
    have hEq : T₀ = vecToTiling (Width3Vec.botVec k) :=
      ((huniq T₀).mp hT₀).trans ((huniq _).mp hbot_min).symm
    subst hEq
    refine ⟨vecToTiling (Width3Vec.topVec k), ?_, ?_, ?_⟩
    · intro T' hup
      have hstep := (upFlip_iff_unitStepUp _ T').mp hup
      rw [tilingToVec_vecToTiling] at hstep
      rcases hstep with ⟨p, hp, _⟩
      have htop : (Width3Vec.topVec k).val p = .pos := rfl
      rw [htop] at hp
      cases h' : (tilingToVec T').val p <;> simp [h', Tri.toInt] at hp
    · have hpath := (width3_rank_and_weights hk (vecToTiling (Width3Vec.topVec k))).2.1
      rw [tilingToVec_vecToTiling, Width3Vec.coordSum_topVec] at hpath
      have heq : (((2 * k - 1 : ℕ) : ℤ) + ((2 * k - 1 : ℕ) : ℤ)).toNat = 4 * k - 2 := by omega
      exact heq ▸ hpath
    · intro T'
      exact ⟨_, (width3_rank_and_weights hk T').2.2.1⟩
  · exact hr

/-! ## Lemma 6(a): Isomorphism with Order Ideals of the Chain of `k - 1` Hexagons -/

/-- Elements of the chain-of-hexagons poset `P_k`: `⟨p, false⟩` is `b_p` and `⟨p, true⟩` is `t_p`
for `p ∈ Fin (2 * k - 1)`. -/
structure HexagonElem (k : ℕ) : Type where
  idx : Fin (2 * k - 1)
  top : Bool
  deriving DecidableEq

instance instFintypeHexagonElem (k : ℕ) : Fintype (HexagonElem k) :=
  Fintype.ofEquiv (Fin (2 * k - 1) × Bool)
    { toFun := fun ⟨p, b⟩ => ⟨p, b⟩
      invFun := fun ⟨p, b⟩ => (p, b)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Explicit 4-level partial order on `HexagonElem k`:
`b_odd < b_even < t_even < t_odd` along adjacent indices (`|p - q| ≤ 1`, and `|p - q| ≤ 2`
between `b_odd` and `t_odd`). -/
def hexLe {k : ℕ} (x y : HexagonElem k) : Prop :=
  x = y ∨
  (x.top = false ∧ y.top = true ∧ x.idx = y.idx) ∨
  (x.top = false ∧ y.top = false ∧ x.idx.val % 2 = 1 ∧
    (y.idx.val + 1 = x.idx.val ∨ x.idx.val + 1 = y.idx.val)) ∨
  (x.top = true ∧ y.top = true ∧ y.idx.val % 2 = 1 ∧
    (x.idx.val + 1 = y.idx.val ∨ y.idx.val + 1 = x.idx.val)) ∨
  (x.top = false ∧ y.top = true ∧
    ((x.idx.val % 2 = 1 ∧ (y.idx.val + 1 = x.idx.val ∨ x.idx.val + 1 = y.idx.val)) ∨
     (y.idx.val % 2 = 1 ∧ (x.idx.val + 1 = y.idx.val ∨ y.idx.val + 1 = x.idx.val)) ∨
     (x.idx.val % 2 = 1 ∧ y.idx.val % 2 = 1 ∧
       (x.idx.val + 2 = y.idx.val ∨ y.idx.val + 2 = x.idx.val))))

instance instPartialOrderHexagonElem (k : ℕ) : PartialOrder (HexagonElem k) where
  le := hexLe
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | h1 | h1 | h1 | h1
    · exact hyz
    · rcases hyz with rfl | h2 | h2 | h2 | h2
      · exact Or.inr (Or.inl h1)
      · rw [h1.2.1] at h2; cases h2.1
      · rw [h1.2.1] at h2; cases h2.1
      · right; right; right; right
        refine ⟨h1.1, h2.2.1, Or.inr (Or.inl ⟨h2.2.2.1, ?_⟩)⟩
        rw [h1.2.2]; exact h2.2.2.2
      · rw [h1.2.1] at h2; cases h2.1
    · rcases hyz with rfl | h2 | h2 | h2 | h2
      · exact Or.inr (Or.inr (Or.inl h1))
      · right; right; right; right
        refine ⟨h1.1, h2.2.1, Or.inl ⟨h1.2.2.1, ?_⟩⟩
        rw [← h2.2.2]; exact h1.2.2.2
      · exfalso; omega
      · rw [h1.2.1] at h2; cases h2.1
      · rcases h2.2.2 with ⟨hy1, _⟩ | ⟨hz1, hyz'⟩ | ⟨hy1, _⟩
        · exfalso; omega
        · by_cases hxz' : x.idx.val = z.idx.val
          · exact Or.inr (Or.inl ⟨h1.1, h2.2.1, Fin.ext hxz'⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1.1, h2.2.1, Or.inr (Or.inr ⟨h1.2.2.1, hz1, by omega⟩)⟩)))
        · exfalso; omega
    · rcases hyz with rfl | h2 | h2 | h2 | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · rw [h1.2.1] at h2; cases h2.1
      · rw [h1.2.1] at h2; cases h2.1
      · exfalso; omega
      · rw [h1.2.1] at h2; cases h2.1
    · rcases hyz with rfl | h2 | h2 | h2 | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))
      · rw [h1.2.1] at h2; cases h2.1
      · rw [h1.2.1] at h2; cases h2.1
      · rcases h1.2.2 with ⟨hx1, hxy'⟩ | ⟨hy1, _⟩ | ⟨_, hy1, _⟩
        · by_cases hxz' : x.idx.val = z.idx.val
          · exact Or.inr (Or.inl ⟨h1.1, h2.2.1, Fin.ext hxz'⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1.1, h2.2.1, Or.inr (Or.inr ⟨hx1, h2.2.2.1, by omega⟩)⟩)))
        · exfalso; omega
        · exfalso; omega
      · rw [h1.2.1] at h2; cases h2.1
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | h1 | h1 | h1 | h1
    · rfl
    · rcases hyx with rfl | h2 | h2 | h2 | h2
      · rfl
      · rw [h1.1] at h2; cases h2.2.1
      · rw [h1.2.1] at h2; cases h2.1
      · rw [h1.1] at h2; cases h2.2.1
      · rw [h1.1] at h2; cases h2.2.1
    · rcases hyx with rfl | h2 | h2 | h2 | h2
      · rfl
      · rw [h1.1] at h2; cases h2.2.1
      · exfalso; omega
      · rw [h1.1] at h2; cases h2.2.1
      · rw [h1.1] at h2; cases h2.2.1
    · rcases hyx with rfl | h2 | h2 | h2 | h2
      · rfl
      · rw [h1.2.1] at h2; cases h2.1
      · rw [h1.2.1] at h2; cases h2.1
      · exfalso; omega
      · rw [h1.2.1] at h2; cases h2.1
    · rcases hyx with rfl | h2 | h2 | h2 | h2
      · rfl
      · rw [h1.1] at h2; cases h2.2.1
      · rw [h1.2.1] at h2; cases h2.1
      · rw [h1.1] at h2; cases h2.2.1
      · rw [h1.1] at h2; cases h2.2.1

/-- An order ideal (down-set) of `HexagonElem k`. -/
structure HexOrderIdeal (k : ℕ) : Type where
  elems : Finset (HexagonElem k)
  lower : ∀ x y : HexagonElem k, y ∈ elems → x ≤ y → x ∈ elems
  deriving DecidableEq

@[ext]
theorem HexOrderIdeal.ext {k : ℕ} {I J : HexOrderIdeal k} (h : I.elems = J.elems) : I = J := by
  cases I; cases J; simp only [HexOrderIdeal.mk.injEq]; exact h

instance instPartialOrderHexOrderIdeal (k : ℕ) : PartialOrder (HexOrderIdeal k) :=
  PartialOrder.lift HexOrderIdeal.elems (fun _ _ h => HexOrderIdeal.ext h)

/-- Map `v ∈ L_k` to its order ideal `I(v) = {b_p : v_p ≥ 0} ∪ {t_p : v_p = +1}`. -/
def vecToHexIdeal {k : ℕ} (v : Width3Vec k) : HexOrderIdeal k where
  elems := Finset.univ.filter fun x : HexagonElem k =>
    if x.top then v.val x.idx = .pos else v.val x.idx ≠ .neg
  lower := by
    intro ⟨px, bx⟩ ⟨py, by'⟩ hy hle
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rcases hle with h | h | h | h | h
    · cases h; exact hy
    · rcases h with ⟨hbx, hby, hpx⟩
      dsimp only at hbx hby hpx
      subst hbx; subst hby; subst hpx
      simp only [↓reduceIte] at hy
      simp only [Bool.false_eq_true, ↓reduceIte, hy, ne_eq, reduceCtorEq, not_false_eq_true]
    · rcases h with ⟨hbx, hby, hodd, hadj⟩
      dsimp only at hbx hby hodd hadj
      subst hbx; subst hby
      simp only [Bool.false_eq_true, ↓reduceIte] at hy ⊢
      intro hneg
      have hi : 2 * (px.val / 2) + 2 < 2 * k - 1 := by omega
      have hpx_eq : px = ⟨2 * (px.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hbd := v.bond (px.val / 2) hi (by rw [← hpx_eq, hneg]; decide)
      rcases hadj with h1 | h1
      · have hpy_eq : py = ⟨2 * (px.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hpy_eq, hbd.1, ← hpx_eq] at hy; exact hy hneg
      · have hpy_eq : py = ⟨2 * (px.val / 2) + 2, hi⟩ := Fin.ext (by dsimp only; omega)
        rw [hpy_eq, hbd.2, ← hpx_eq] at hy; exact hy hneg
    · rcases h with ⟨hbx, hby, hodd, hadj⟩
      dsimp only at hbx hby hodd hadj
      subst hbx; subst hby
      simp only [↓reduceIte] at hy ⊢
      have hi : 2 * (py.val / 2) + 2 < 2 * k - 1 := by omega
      have hpy_eq : py = ⟨2 * (py.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hbd := v.bond (py.val / 2) hi (by rw [← hpy_eq, hy]; decide)
      rcases hadj with h1 | h1
      · have hpx_eq : px = ⟨2 * (py.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hpx_eq, hbd.1, ← hpy_eq, hy]
      · have hpx_eq : px = ⟨2 * (py.val / 2) + 2, hi⟩ := Fin.ext (by dsimp only; omega)
        rw [hpx_eq, hbd.2, ← hpy_eq, hy]
    · rcases h with ⟨hbx, hby, hcases⟩
      dsimp only at hbx hby hcases
      subst hbx; subst hby
      simp only [↓reduceIte] at hy
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro hneg
      rcases hcases with ⟨hxodd, hadj⟩ | ⟨hyodd, hadj⟩ | ⟨hxodd, hyodd, hadj⟩
      · have hi : 2 * (px.val / 2) + 2 < 2 * k - 1 := by omega
        have hpx_eq : px = ⟨2 * (px.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hbd := v.bond (px.val / 2) hi (by rw [← hpx_eq, hneg]; decide)
        rcases hadj with h1 | h1
        · have hpy_eq : py = ⟨2 * (px.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hpy_eq, hbd.1, ← hpx_eq, hneg] at hy; cases hy
        · have hpy_eq : py = ⟨2 * (px.val / 2) + 2, hi⟩ := Fin.ext (by dsimp only; omega)
          rw [hpy_eq, hbd.2, ← hpx_eq, hneg] at hy; cases hy
      · have hi : 2 * (py.val / 2) + 2 < 2 * k - 1 := by omega
        have hpy_eq : py = ⟨2 * (py.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hbd := v.bond (py.val / 2) hi (by rw [← hpy_eq, hy]; decide)
        rcases hadj with h1 | h1
        · have hpx_eq : px = ⟨2 * (py.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hpx_eq, hbd.1, ← hpy_eq, hy] at hneg; cases hneg
        · have hpx_eq : px = ⟨2 * (py.val / 2) + 2, hi⟩ := Fin.ext (by dsimp only; omega)
          rw [hpx_eq, hbd.2, ← hpy_eq, hy] at hneg; cases hneg
      · have hix : 2 * (px.val / 2) + 2 < 2 * k - 1 := by omega
        have hiy : 2 * (py.val / 2) + 2 < 2 * k - 1 := by omega
        have hpx_eq : px = ⟨2 * (px.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hpy_eq : py = ⟨2 * (py.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hbdx := v.bond (px.val / 2) hix (by rw [← hpx_eq, hneg]; decide)
        have hbdy := v.bond (py.val / 2) hiy (by rw [← hpy_eq, hy]; decide)
        rcases hadj with h1 | h1
        · have hm : (⟨2 * (px.val / 2) + 2, hix⟩ : Fin (2 * k - 1)) = ⟨2 * (py.val / 2), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hcontra : v.val ⟨2 * (px.val / 2) + 2, hix⟩ = .neg := by rw [hbdx.2, ← hpx_eq, hneg]
          rw [hm, hbdy.1, ← hpy_eq, hy] at hcontra; cases hcontra
        · have hm : (⟨2 * (py.val / 2) + 2, hiy⟩ : Fin (2 * k - 1)) = ⟨2 * (px.val / 2), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hcontra : v.val ⟨2 * (py.val / 2) + 2, hiy⟩ = .pos := by rw [hbdy.2, ← hpy_eq, hy]
          rw [hm, hbdx.1, ← hpx_eq, hneg] at hcontra; cases hcontra

/-- Inverse map from `HexOrderIdeal k` to `Width3Vec k`. -/
def hexIdealToVec {k : ℕ} (I : HexOrderIdeal k) : Width3Vec k where
  val := fun p =>
    if ⟨p, true⟩ ∈ I.elems then .pos
    else if ⟨p, false⟩ ∈ I.elems then .zero
    else .neg
  bond := by
    intro i hi hne
    let pm : Fin (2 * k - 1) := ⟨2 * i + 1, by omega⟩
    let pl : Fin (2 * k - 1) := ⟨2 * i, by omega⟩
    let pr : Fin (2 * k - 1) := ⟨2 * i + 2, hi⟩
    by_cases ht : (⟨pm, true⟩ : HexagonElem k) ∈ I.elems
    · have htl : (⟨pl, true⟩ : HexagonElem k) ∈ I.elems :=
        I.lower ⟨pl, true⟩ ⟨pm, true⟩ ht
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by dsimp [pm]; omega, Or.inl rfl⟩))))
      have htr : (⟨pr, true⟩ : HexagonElem k) ∈ I.elems :=
        I.lower ⟨pr, true⟩ ⟨pm, true⟩ ht
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by dsimp [pm]; omega, Or.inr rfl⟩))))
      simp [pm, pl, pr, ht, htl, htr]
    · by_cases hb : (⟨pm, false⟩ : HexagonElem k) ∈ I.elems
      · simp [pm, ht, hb] at hne
      · have hbl : (⟨pl, false⟩ : HexagonElem k) ∉ I.elems := fun hm =>
          hb (I.lower ⟨pm, false⟩ ⟨pl, false⟩ hm
            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by dsimp [pm]; omega, Or.inl rfl⟩))))
        have hbr : (⟨pr, false⟩ : HexagonElem k) ∉ I.elems := fun hm =>
          hb (I.lower ⟨pm, false⟩ ⟨pr, false⟩ hm
            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by dsimp [pm]; omega, Or.inr rfl⟩))))
        have htl : (⟨pl, true⟩ : HexagonElem k) ∉ I.elems := fun hm =>
          hbl (I.lower ⟨pl, false⟩ ⟨pl, true⟩ hm (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        have htr : (⟨pr, true⟩ : HexagonElem k) ∉ I.elems := fun hm =>
          hbr (I.lower ⟨pr, false⟩ ⟨pr, true⟩ hm (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        simp [pm, pl, pr, ht, hb, hbl, hbr, htl, htr]

/-- **Phase 4 Lemma 6(a)**: Order isomorphism `Width3Vec k ≃o HexOrderIdeal k` (`L_k ≅ J(P_k)`). -/
def width3VecOrderIsoHexIdeal (k : ℕ) : Width3Vec k ≃o HexOrderIdeal k where
  toFun := vecToHexIdeal
  invFun := hexIdealToVec
  left_inv := fun v => by
    ext p
    simp only [hexIdealToVec, vecToHexIdeal, Finset.mem_filter, Finset.mem_univ, true_and]
    cases v.val p <;> simp
  right_inv := fun I => by
    ext ⟨p, b⟩
    simp only [vecToHexIdeal, hexIdealToVec]
    cases b with
    | true =>
      by_cases ht : (⟨p, true⟩ : HexagonElem k) ∈ I.elems
      · simp [ht]
      · by_cases hb : (⟨p, false⟩ : HexagonElem k) ∈ I.elems <;> simp [ht, hb]
    | false =>
      by_cases ht : (⟨p, true⟩ : HexagonElem k) ∈ I.elems
      · have hb : (⟨p, false⟩ : HexagonElem k) ∈ I.elems :=
          I.lower ⟨p, false⟩ ⟨p, true⟩ ht (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        simp [ht, hb]
      · by_cases hb : (⟨p, false⟩ : HexagonElem k) ∈ I.elems <;> simp [ht, hb]
  map_rel_iff' := by
    intro v w
    change (vecToHexIdeal v).elems ⊆ (vecToHexIdeal w).elems ↔ ∀ p, v.val p ≤ w.val p
    constructor
    · intro hsub p
      have h1 : (⟨p, true⟩ : HexagonElem k) ∈ (vecToHexIdeal v).elems →
          (⟨p, true⟩ : HexagonElem k) ∈ (vecToHexIdeal w).elems := fun hm => hsub hm
      have h0 : (⟨p, false⟩ : HexagonElem k) ∈ (vecToHexIdeal v).elems →
          (⟨p, false⟩ : HexagonElem k) ∈ (vecToHexIdeal w).elems := fun hm => hsub hm
      simp only [vecToHexIdeal, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h0
      cases hv : v.val p <;> cases hw : w.val p <;> simp_all <;> decide
    · intro hle ⟨p, b⟩ hm
      simp only [vecToHexIdeal, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      have hp := hle p
      cases b with
      | true =>
        simp only [↓reduceIte] at hm ⊢
        rw [hm] at hp
        cases hw : w.val p <;> simp [hw] at hp ⊢
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
        intro hw
        rw [hw] at hp
        cases hv : v.val p <;> simp [hv] at hp hm
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)

/-- Cardinality of the order ideal `I(v)` equals the flip rank `(2 * k - 1) + coordSum v`. -/
theorem card_vecToHexIdeal {k : ℕ} (v : Width3Vec k) :
    ((vecToHexIdeal v).elems.card : ℤ) = ((2 * k - 1 : ℕ) : ℤ) + v.coordSum := by
  have hpart : (vecToHexIdeal v).elems =
      (Finset.univ.filter fun p : Fin (2 * k - 1) => v.val p ≠ .neg).image (fun p => ⟨p, false⟩) ∪
      (Finset.univ.filter fun p : Fin (2 * k - 1) => v.val p = .pos).image (fun p => ⟨p, true⟩) := by
    ext ⟨p, b⟩
    simp only [vecToHexIdeal, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, HexagonElem.mk.injEq]
    cases b <;> simp
  have hdisj : Disjoint
      ((Finset.univ.filter fun p : Fin (2 * k - 1) => v.val p ≠ .neg).image (fun p => (⟨p, false⟩ : HexagonElem k)))
      ((Finset.univ.filter fun p : Fin (2 * k - 1) => v.val p = .pos).image (fun p => (⟨p, true⟩ : HexagonElem k))) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    cases h
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b h => (HexagonElem.mk.inj h).1),
    Finset.card_image_of_injective _ (fun a b h => (HexagonElem.mk.inj h).1)]
  rw [Nat.cast_add, Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_add_distrib]
  unfold Width3Vec.coordSum
  have hconst : ((2 * k - 1 : ℕ) : ℤ) = ∑ _p : Fin (2 * k - 1), (1 : ℤ) := by simp
  rw [hconst, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases v.val p <;> simp [Tri.toInt]

end DominoFlips
