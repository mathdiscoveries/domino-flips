/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.OfFn
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Domino-Flip Rank Unimodality on Width-3 Rectangles and Non-Unimodal Young Diagrams

Self-contained Mathlib-only challenge specification for all 5 of 5 proved main results
(zero project imports and zero `by` tactic blocks inside definitions so Palomar Comparator
matches kernel expressions identically):
1. `paper_thm1_width3_main` (Theorem 1: width-3 rank symmetry, unimodality, and flat-row stack).
2. `paper_prop2_slice_lattice` (Proposition 2: existence of slice-lattice and hexagon-poset equivalences `L(3, 2k) ≃ L_k ≃ J(P_k)`, witnessed by named `tilingToVec`/`vecToHexIdeal` in `DominoFlips/ChallengeBridge.lean`, plus GF/matrix).
3. `paper_lem3_um_involution` (Lemma 3: admissible UM-word sum formula for `k ≥ 1` via signed path-matching cancellation, event-free coefficient-difference identities for `k ≥ 2` proved from that formula via the reflection involution `phi` in `DominoFlips/UMWords.lean`, the five clauses of `SatisfiesCond14` and the step inequality for `k ≥ 2`, and strict positivity for `j < 2k` when `k = 4` or `k ≥ 6`).
4. `paper_prop4_rect_sym_failures` (Proposition 4: forced palindromy and structural obstructions).
5. `paper_prop5_worked_and_staircase` (Proposition 5: Young-board grading, worked boards, 40-square dip).
-/

@[expose] public section

namespace DominoFlips.Challenge

/-! ## Boards, Dominoes, Tilings, and Flip Poset -/

abbrev Board := Finset (ℕ × ℕ)

def isBlue (r c : ℕ) : Bool := (r + c) % 2 == 0

def rectBoard (m n : ℕ) : Board :=
  (Finset.range m) ×ˢ (Finset.range n)

def youngBoard (parts : List ℕ) : Board :=
  (Finset.range parts.length).biUnion fun r =>
    (Finset.range (parts.getD r 0)).image fun c => (r, c)

def IsYoungBoard (B : Board) : Prop :=
  ∀ r c r' c', (r, c) ∈ B → r' ≤ r → c' ≤ c → (r', c') ∈ B

inductive Domino : Type
  | horiz (r c : ℕ)
  | vert (r c : ℕ)
  deriving DecidableEq, Repr

def Domino.cells : Domino → Finset (ℕ × ℕ)
  | .horiz r c => {(r, c), (r, c + 1)}
  | .vert r c => {(r, c), (r + 1, c)}

def Domino.vertWeight : Domino → ℤ
  | .horiz _ _ => 0
  | .vert r c => if isBlue r c then -(c : ℤ) else (c : ℤ)

structure Tiling (B : Board) : Type where
  doms : Finset Domino
  subset_board : ∀ d ∈ doms, d.cells ⊆ B
  pairwise_disjoint : (doms : Set Domino).PairwiseDisjoint Domino.cells
  biUnion_eq : doms.biUnion Domino.cells = B

def Tiling.psi {B : Board} (T : Tiling B) : ℤ :=
  ∑ d ∈ T.doms, d.vertWeight

def hPair (r c : ℕ) : Finset Domino :=
  {Domino.horiz r c, Domino.horiz (r + 1) c}

def vPair (r c : ℕ) : Finset Domino :=
  {Domino.vert r c, Domino.vert r (c + 1)}

def UpFlipAt (B : Board) (r c : ℕ) (T₁ T₂ : Tiling B) : Prop :=
  if isBlue r c then
    hPair r c ⊆ T₁.doms ∧ T₂.doms = (T₁.doms \ hPair r c) ∪ vPair r c
  else
    vPair r c ⊆ T₁.doms ∧ T₂.doms = (T₁.doms \ vPair r c) ∪ hPair r c

def UpFlip (B : Board) (T₁ T₂ : Tiling B) : Prop :=
  ∃ r c, UpFlipAt B r c T₁ T₂

inductive UpFlipPath (B : Board) : ℕ → Tiling B → Tiling B → Prop
  | refl (T : Tiling B) : UpFlipPath B 0 T T
  | step {n : ℕ} {T₁ T₂ T₃ : Tiling B} :
      UpFlip B T₁ T₂ → UpFlipPath B n T₂ T₃ → UpFlipPath B (n + 1) T₁ T₃

def IsMinimalTiling (B : Board) (T : Tiling B) : Prop :=
  ∀ T' : Tiling B, ¬ UpFlip B T' T

def IsUnimodal (l : List ℕ) : Prop :=
  ∃ m : ℕ,
    (∀ i j (hj : j < l.length) (hij : i ≤ j), j ≤ m → l[i]'(Nat.lt_of_le_of_lt hij hj) ≤ l[j]) ∧
    (∀ i j (hj : j < l.length) (hij : i ≤ j), m ≤ i → l[j] ≤ l[i]'(Nat.lt_of_le_of_lt hij hj))

def IsSymmetric (l : List ℕ) : Prop :=
  l.reverse = l

def IsLogConcave (l : List ℕ) : Prop :=
  ∀ i (hi : i + 2 < l.length),
    l[i]'(Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)) * l[i + 2]'hi ≤
      l[i + 1]'(Nat.lt_of_succ_lt hi) * l[i + 1]'(Nat.lt_of_succ_lt hi)

noncomputable def tilingRankCount (B : Board) (k : ℕ) : ℕ :=
  Nat.card {T : Tiling B //
    ∃ T₀ : Tiling B, (∀ T' : Tiling B, IsMinimalTiling B T' ↔ T' = T₀) ∧
      UpFlipPath B k T₀ T}

noncomputable def rankCountList (B : Board) (maxRank : ℕ) : List ℕ :=
  List.ofFn fun k : Fin (maxRank + 1) => tilingRankCount B k.val

noncomputable def upFlipCount (B : Board) : ℕ :=
  Nat.card {p : Tiling B × Tiling B // UpFlip B p.1 p.2}

def staircase40 : Board := youngBoard [8, 7, 6, 6, 6, 6, 1]

noncomputable def rankPolyReal (B : Board) (maxRank : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (maxRank + 1),
    Polynomial.C (tilingRankCount B i : ℝ) * Polynomial.X ^ i

/-! ## Slice-Lattice Vectors `Width3Vec k` and Hexagon-Chain Poset `P_k` -/

inductive Tri : Type
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

def Tri.toInt : Tri → ℤ
  | .neg => -1
  | .zero => 0
  | .pos => 1

def Tri.toNat : Tri → ℕ
  | .neg => 0
  | .zero => 1
  | .pos => 2

def Tri.ofFin3 : Fin 3 → Tri
  | ⟨0, _⟩ => .neg
  | ⟨1, _⟩ => .zero
  | ⟨_, _⟩ => .pos

def Tri.toFin3 : Tri → Fin 3
  | .neg => ⟨0, Nat.zero_lt_succ 2⟩
  | .zero => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  | .pos => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

def Tri.equivFin3 : Fin 3 ≃ Tri where
  toFun := Tri.ofFin3
  invFun := Tri.toFin3
  left_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  right_inv
    | .neg => rfl
    | .zero => rfl
    | .pos => rfl

instance instFintypeTri : Fintype Tri :=
  Fintype.ofEquiv (Fin 3) Tri.equivFin3

def IsWidth3Vec (k : ℕ) (v : Fin (2 * k - 1) → Tri) : Prop :=
  ∀ (i : ℕ) (hi : 2 * i + 2 < 2 * k - 1),
    v ⟨2 * i + 1, Nat.lt_of_succ_lt hi⟩ ≠ .zero →
    v ⟨2 * i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩ = v ⟨2 * i + 1, Nat.lt_of_succ_lt hi⟩ ∧
    v ⟨2 * i + 2, hi⟩ = v ⟨2 * i + 1, Nat.lt_of_succ_lt hi⟩

structure Width3Vec (k : ℕ) : Type where
  val : Fin (2 * k - 1) → Tri
  bond : IsWidth3Vec k val
  deriving DecidableEq

noncomputable instance Width3Vec.instFintype (k : ℕ) : Fintype (Width3Vec k) :=
  letI := Classical.decPred (IsWidth3Vec k)
  Fintype.ofEquiv {v : Fin (2 * k - 1) → Tri // IsWidth3Vec k v}
    { toFun := fun ⟨v, hv⟩ => ⟨v, hv⟩
      invFun := fun v => ⟨v.val, v.bond⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }

def Width3Vec.coordSum {k : ℕ} (v : Width3Vec k) : ℤ :=
  ∑ p : Fin (2 * k - 1), (v.val p).toInt

def Width3Vec.botVec (k : ℕ) : Width3Vec k where
  val := fun _ => .neg
  bond := fun _ _ _ => ⟨rfl, rfl⟩

def Width3Vec.le {k : ℕ} (v w : Width3Vec k) : Prop :=
  ∀ p : Fin (2 * k - 1), (v.val p).toNat ≤ (w.val p).toNat

def Width3Vec.covBy {k : ℕ} (v w : Width3Vec k) : Prop :=
  v.le w ∧ v ≠ w ∧ ∀ u : Width3Vec k, v.le u → u.le w → u = v ∨ u = w

def Width3Vec.UnitStepUp {k : ℕ} (v w : Width3Vec k) : Prop :=
  ∃ p : Fin (2 * k - 1),
    (w.val p).toInt = (v.val p).toInt + 1 ∧ ∀ q, q ≠ p → w.val q = v.val q

structure HexagonElem (k : ℕ) : Type where
  idx : Fin (2 * k - 1)
  top : Bool
  deriving DecidableEq

instance instFintypeHexagonElem (k : ℕ) : Fintype (HexagonElem k) :=
  Fintype.ofEquiv (Fin (2 * k - 1) × Bool)
    { toFun := fun ⟨p, b⟩ => ⟨p, b⟩
      invFun := fun x => (x.idx, x.top)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }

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

def hexCovBy {k : ℕ} (x y : HexagonElem k) : Prop :=
  hexLe x y ∧ x ≠ y ∧ ∀ z : HexagonElem k, hexLe x z → hexLe z y → z = x ∨ z = y

structure HexOrderIdeal (k : ℕ) : Type where
  elems : Finset (HexagonElem k)
  lower : ∀ x y : HexagonElem k, y ∈ elems → hexLe x y → x ∈ elems
  deriving DecidableEq

/-! ## Laurent Polynomials, Generating Function `S_k`, `D_k`, `V_k`, and Transfer Matrix -/

abbrev LPoly := LaurentPolynomial ℤ

noncomputable def qPow (n : ℤ) : LPoly := LaurentPolynomial.T n

noncomputable def uPoly : LPoly := qPow 1 + qPow (-1)

noncomputable def cPoly : LPoly := qPow 2 + qPow 1 + qPow (-1) + qPow (-2)

noncomputable def blockPoly (j : ℕ) : LPoly := ∑ s ∈ Finset.Icc (-(j : ℤ)) (j : ℤ), qPow s

def IsSymmLP (f : LPoly) : Prop :=
  ∀ s : ℤ, f.coeff (-s) = f.coeff s

def IsBlockNonneg (f : LPoly) : Prop :=
  ∃ (N : ℕ) (m : ℕ → ℕ), f = ∑ j ∈ Finset.range N, (m j : LPoly) * blockPoly j

noncomputable def S : ℕ → LPoly
  | 0 => 1
  | k + 1 => ∑ v : Width3Vec (k + 1), qPow v.coordSum

noncomputable def Tmat : Matrix (Fin 3) (Fin 3) LPoly :=
  !![1, 1, 1;
     qPow 1, qPow 1 + qPow 2, qPow 1;
     qPow (-1), qPow (-1), qPow (-1) + qPow (-2)]

noncomputable def D : ℕ → LPoly
  | 0 => 1
  | k + 1 => S (k + 1) - S k

noncomputable def V : ℕ → LPoly
  | 0 => 1
  | 1 => cPoly
  | n + 2 => cPoly * V (n + 1) - V n

/-! ## Admissible UM-Words and Event-Free Counts -/

structure StepWord (m : ℕ) where
  val : Fin m → Tri
  even_nonzero : ∀ p : Fin m, p.val % 2 = 0 → val p ≠ .zero
  deriving DecidableEq

abbrev UMWord (k : ℕ) := StepWord (2 * k - 1)

noncomputable instance instFintypeStepWord (m : ℕ) : Fintype (StepWord m) :=
  letI := Classical.decPred (fun f : Fin m → Tri => ∀ p : Fin m, p.val % 2 = 0 → f p ≠ .zero)
  Fintype.ofEquiv {f : Fin m → Tri // ∀ p : Fin m, p.val % 2 = 0 → f p ≠ .zero}
    { toFun := fun ⟨f, hf⟩ => ⟨f, hf⟩
      invFun := fun y => ⟨y.val, y.even_nonzero⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }

def StepWord.prefixHeight {m : ℕ} (y : StepWord m) (r : ℕ) : ℤ :=
  ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < r), (y.val i).toInt

def StepWord.endHeight {m : ℕ} (y : StepWord m) : ℤ :=
  y.prefixHeight m

def StepWord.Admissible {m : ℕ} (y : StepWord m) : Prop :=
  ∀ p : ℕ, ∀ hp : p + 1 < m,
    ¬ (y.val ⟨p, Nat.lt_of_succ_lt hp⟩ = .pos ∧ y.val ⟨p + 1, hp⟩ = .neg ∧ 0 ≤ y.prefixHeight p) ∧
    ¬ (y.val ⟨p, Nat.lt_of_succ_lt hp⟩ = .neg ∧ y.val ⟨p + 1, hp⟩ = .pos ∧ y.prefixHeight p ≤ -1)

def EventA {m : ℕ} (y : StepWord m) (p : ℕ) : Prop :=
  ∃ hp : p < m, p % 2 = 1 ∧ y.prefixHeight p = 0 ∧ (y.val ⟨p, hp⟩ = .zero ∨ y.val ⟨p, hp⟩ = .neg)

def EventB {m : ℕ} (y : StepWord m) (p : ℕ) : Prop :=
  ∃ hp : p < m, p % 2 = 1 ∧ y.prefixHeight p = -1 ∧ (y.val ⟨p, hp⟩ = .zero ∨ y.val ⟨p, hp⟩ = .pos)

def EventT {m : ℕ} (y : StepWord m) (p : ℕ) : Prop :=
  ∃ hp2 : p + 2 < m, p % 2 = 0 ∧ y.prefixHeight p = 0 ∧
    ((y.val ⟨p, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hp2)⟩ = .neg ∧
      y.val ⟨p + 1, Nat.lt_of_succ_lt hp2⟩ = .neg ∧
      y.val ⟨p + 2, hp2⟩ = .neg) ∨
     (y.val ⟨p, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hp2)⟩ = .pos ∧
      y.val ⟨p + 1, Nat.lt_of_succ_lt hp2⟩ = .zero ∧
      y.val ⟨p + 2, hp2⟩ = .pos))

def EventT' {m : ℕ} (y : StepWord m) (p : ℕ) : Prop :=
  ∃ i0 i1 i2 : Fin m,
    i0.val + 3 = m ∧ i1.val + 2 = m ∧ i2.val + 1 = m ∧
    p = i1.val ∧ p % 2 = 1 ∧ y.prefixHeight p = 1 ∧
    y.val i0 = .neg ∧ y.val i2 = .neg ∧
    (y.val i1 = .neg ∨ y.val i1 = .zero)

def HasEvent {m : ℕ} (y : StepWord m) (p : ℕ) : Prop :=
  EventA y p ∨ EventB y p ∨ EventT y p ∨ EventT' y p

def StepWord.EventFree {m : ℕ} (y : StepWord m) : Prop :=
  ∀ p < m, ¬ HasEvent y p

def StepWord.SatisfiesCond14 {k' : ℕ} (y : StepWord (2 * k' + 3)) : Prop :=
  (∀ r ≤ 2 * k' + 3, 0 ≤ y.prefixHeight r) ∧
  (∀ p (hp : p + 1 < 2 * k' + 3),
    ¬ (y.val ⟨p, Nat.lt_of_succ_lt hp⟩ = .pos ∧ y.val ⟨p + 1, hp⟩ = .neg)) ∧
  (∀ p (hp : p < 2 * k' + 3), p % 2 = 1 → y.prefixHeight p = 0 → y.val ⟨p, hp⟩ = .pos) ∧
  (∀ p (hp2 : p + 2 < 2 * k' + 3), p % 2 = 0 → y.prefixHeight p = 0 →
    ¬ (y.val ⟨p, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hp2)⟩ = .pos ∧
       y.val ⟨p + 1, Nat.lt_of_succ_lt hp2⟩ = .zero ∧
       y.val ⟨p + 2, hp2⟩ = .pos)) ∧
  ¬ (y.endHeight = 0 ∧
      y.val ⟨2 * k', Nat.lt_add_of_pos_right (Nat.succ_pos 2)⟩ = .neg ∧
      y.val ⟨2 * k' + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩ = .zero ∧
      y.val ⟨2 * k' + 2, Nat.lt_succ_self _⟩ = .neg)

noncomputable def eventFreeCount (k j : ℕ) : ℕ :=
  letI := Classical.decPred
    (fun y : UMWord k => y.Admissible ∧ y.EventFree ∧ y.endHeight = (j : ℤ))
  ((Finset.univ : Finset (UMWord k)).filter fun y =>
    y.Admissible ∧ y.EventFree ∧ y.endHeight = (j : ℤ)).card

noncomputable def width3BlockMult (k j : ℕ) : ℕ :=
  (if j = 1 then 1 else 0) + ∑ i ∈ Finset.Icc 2 k, eventFreeCount i j

/-! ## Compared Main Results (5 of 5 Proved Main Results) -/

/-- **Theorem 1 (Width-3 Rank Symmetry, Unimodality, and Flat-Row Stack)**. -/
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
  sorry

/-- **Proposition 2 (Slice Lattice `L_k`, Exact Generating Function, and Hexagon Poset `P_k`)**:
Comparator checks existence of equivalences `e` and `f` with the stated flip, reachability, cover,
and coordinate-sum properties; `DominoFlips/ChallengeBridge.lean` and `DominoFlips/PaperDraft2.lean`
construct them from the named maps `tilingToVec` and `vecToHexIdeal`. -/
theorem paper_prop2_slice_lattice :
    (∀ k : ℕ, 1 ≤ k →
      ∃ e : Tiling (rectBoard 3 (2 * k)) ≃ Width3Vec k,
        (∀ T₁ T₂ : Tiling (rectBoard 3 (2 * k)),
          UpFlip (rectBoard 3 (2 * k)) T₁ T₂ ↔ Width3Vec.UnitStepUp (e T₁) (e T₂)) ∧
        (∀ T₁ T₂ : Tiling (rectBoard 3 (2 * k)),
          (∃ n : ℕ, UpFlipPath (rectBoard 3 (2 * k)) n T₁ T₂) ↔ (e T₁).le (e T₂)) ∧
        (∀ v w : Width3Vec k, v.covBy w ↔ Width3Vec.UnitStepUp v w) ∧
        (∀ T : Tiling (rectBoard 3 (2 * k)),
          IsMinimalTiling (rectBoard 3 (2 * k)) (e.symm (Width3Vec.botVec k)) ∧
          UpFlipPath (rectBoard 3 (2 * k)) (((2 * k - 1 : ℕ) : ℤ) + (e T).coordSum).toNat
            (e.symm (Width3Vec.botVec k)) T ∧
          T.psi = (e T).coordSum) ∧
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
        Nat.card (Tiling (rectBoard 3 (2 * (k + 2)))) +
          Nat.card (Tiling (rectBoard 3 (2 * k))) =
        4 * Nat.card (Tiling (rectBoard 3 (2 * (k + 1)))))) ∧
    (∀ k : ℕ, 1 ≤ k →
      Fintype.card (HexagonElem k) = 4 * k - 2 ∧
      (∃ f : Width3Vec k ≃ HexOrderIdeal k,
        (∀ v w : Width3Vec k, (f v).elems ⊆ (f w).elems ↔ v.le w) ∧
        (∀ v : Width3Vec k,
          ((f v).elems.card : ℤ) = ((2 * k - 1 : ℕ) : ℤ) + v.coordSum)) ∧
      (∀ x y : HexagonElem k, hexCovBy x y ↔
        (x.top = false ∧ y.top = true ∧ x.idx = y.idx ∧ x.idx.val % 2 = 0) ∨
        (x.top = false ∧ y.top = false ∧ x.idx.val % 2 = 1 ∧
          (y.idx.val + 1 = x.idx.val ∨ x.idx.val + 1 = y.idx.val)) ∨
        (x.top = true ∧ y.top = true ∧ y.idx.val % 2 = 1 ∧
          (x.idx.val + 1 = y.idx.val ∨ y.idx.val + 1 = x.idx.val)))) := by
  sorry

/-- **Lemma 3 (Admissible UM-Word Model, Event-Free Coefficient-Difference Identities, and Strict Positivity)**:
The comparator checks the admissible-word sum for `k ≥ 1`. For `k ≥ 2` it checks symmetry,
the coefficient differences and block expansion, the five clauses of `SatisfiesCond14` as a
characterization of admissible event-free words, and the step inequality. Strict positivity
holds for `j < 2k` when `k = 4` or `k ≥ 6`. For `k ≥ 2`, `phi` in `DominoFlips/UMWords.lean`
fixes event-free words and acts on admissible words with an event as an involution
sending final height `h` to `-1 - h`. -/
theorem paper_lem3_um_involution :
    (∀ k : ℕ, 1 ≤ k →
      letI := Classical.decPred (StepWord.Admissible (m := 2 * k - 1))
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
      0 < eventFreeCount k j ∧ (D k).coeff ((j + 1 : ℕ) : ℤ) < (D k).coeff (j : ℤ)) := by
  sorry

/-- **Proposition 4 (Forced Palindromy and Structural Proof Obstructions)**. -/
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
      (M 1 1 * M 2 2 - M 1 2 * M 2 1) = blockPoly 2 → False) := by
  sorry

/-- **Proposition 5 (Universal Young-Board Grading, Worked Boards, and 40-Square Staircase Dip)**. -/
theorem paper_prop5_worked_and_staircase :
    (∀ B : Board, IsYoungBoard B → Nonempty (Tiling B) →
      ∃ T₀ : Tiling B,
        IsMinimalTiling B T₀ ∧
        (∀ T : Tiling B, IsMinimalTiling B T ↔ T = T₀) ∧
        (∀ T : Tiling B, ∃! n : ℕ, UpFlipPath B n T₀ T) ∧
        (∀ T : Tiling B, UpFlipPath B (T.psi - T₀.psi).toNat T₀ T ∧ T₀.psi ≤ T.psi) ∧
        (∀ k : ℕ, tilingRankCount B k =
          Nat.card {T : Tiling B // T.psi = T₀.psi + (k : ℤ)})) ∧
    (Nat.card (Tiling (rectBoard 2 3)) = 3 ∧
      upFlipCount (rectBoard 2 3) = 2 ∧
      rankCountList (rectBoard 2 3) 2 = [1, 1, 1] ∧
      IsUnimodal (rankCountList (rectBoard 2 3) 2) ∧
      Nat.card (Tiling (rectBoard 3 2)) = 3 ∧
      upFlipCount (rectBoard 3 2) = 2 ∧
      rankCountList (rectBoard 3 2) 2 = [1, 1, 1] ∧
      Nat.card (Tiling (rectBoard 3 4)) = 11 ∧
      upFlipCount (rectBoard 3 4) = 14 ∧
      rankCountList (rectBoard 3 4) 6 = [1, 1, 2, 3, 2, 1, 1] ∧
      Nat.card (Tiling (rectBoard 4 4)) = 36 ∧
      upFlipCount (rectBoard 4 4) = 70 ∧
      rankCountList (rectBoard 4 4) 10 = [1, 1, 2, 5, 6, 6, 6, 5, 2, 1, 1] ∧
      IsSymmetric (rankCountList (rectBoard 4 4) 10) ∧
      IsUnimodal (rankCountList (rectBoard 4 4) 10) ∧
      (tilingRankCount (rectBoard 4 4) 4 = 6 ∧
        tilingRankCount (rectBoard 4 4) 5 = 6 ∧
        tilingRankCount (rectBoard 4 4) 6 = 6) ∧
      Nat.card (Tiling (rectBoard 3 6)) = 41 ∧
      upFlipCount (rectBoard 3 6) = 78 ∧
      rankCountList (rectBoard 3 6) 10 = [1, 2, 3, 5, 6, 7, 6, 5, 3, 2, 1] ∧
      S 3 = blockPoly 5 + blockPoly 4 + blockPoly 3 + 2 * blockPoly 2 + blockPoly 1 + blockPoly 0 ∧
      Nat.card (Tiling (rectBoard 3 8)) = 153 ∧
      rankCountList (rectBoard 3 8) 14 =
        [1, 3, 5, 9, 13, 16, 19, 21, 19, 16, 13, 9, 5, 3, 1] ∧
      S 4 = blockPoly 7 + 2 * blockPoly 6 + 2 * blockPoly 5 + 4 * blockPoly 4 +
        4 * blockPoly 3 + 3 * blockPoly 2 + 3 * blockPoly 1 + 2 * blockPoly 0 ∧
      Nat.card (Tiling (rectBoard 4 6)) = 281 ∧
      rankCountList (rectBoard 4 6) 18 =
        [1, 2, 3, 7, 11, 16, 24, 31, 35, 35, 34, 29, 20, 14, 10, 5, 2, 1, 1] ∧
      IsUnimodal (rankCountList (rectBoard 4 6) 18) ∧
      ¬ IsSymmetric (rankCountList (rectBoard 4 6) 18)) ∧
    (IsYoungBoard staircase40 ∧
      staircase40.card = 40 ∧
      Nat.card (Tiling staircase40) = 580 ∧
      rankCountList staircase40 26 =
        [1, 1, 2, 5, 8, 11, 16, 23, 29, 34, 40, 47, 49, 48, 49, 47, 40, 34, 29, 23, 16, 11, 8, 5, 2, 1, 1] ∧
      (tilingRankCount staircase40 11 = 47 ∧
        tilingRankCount staircase40 12 = 49 ∧
        tilingRankCount staircase40 13 = 48 ∧
        tilingRankCount staircase40 14 = 49 ∧
        tilingRankCount staircase40 15 = 47) ∧
      ¬ IsUnimodal (rankCountList staircase40 26)) := by
  sorry

end DominoFlips.Challenge
