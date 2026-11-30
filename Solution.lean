/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.NatCard
public import DominoFlips.PaperDraft2

import Mathlib.Tactic

/-!
# Palomar Solution: Domino Flips on a Rectangle (137 Compared Theorems)

Self-contained Lean 4.35 + Mathlib specification of chessboard-oriented `2 × 2` domino flips
on finite grid boards and rectangles, covering all 5 of 5 proved main results (Theorem 1,
Proposition 2, Lemma 3, Proposition 4, and Proposition 5):
1. Unconditional rank-symmetry, rank-unimodality, and centered flat-row decomposition of
   every tileable width-3 rectangle (`3 × 2k` and `2k × 3`, `k ≥ 1`) plus odd-length emptiness.
2. Slice-lattice isomorphism `L(3, 2k) ≅ L_k ≅ J(P_k)` onto the order ideals of the
   `(4k - 2)`-element hexagon-chain poset `P_k` (with exact Hasse-diagram cover relations),
   formal power series identity `(1 - x)(1 - c x + x²) ∑ S_k x^k = (1 - q² x)(1 - q⁻² x)`,
   `D_k = u V_{k-1}(c)`, `3 × 3` transfer matrix `T`, and OEIS `A001835` recurrence.
3. Admissible UM-word model `D_k = ∑_{y ∈ W_k} q^{H(y)}`, four-type reflection involution
   `a_j - a_{j+1} = f_{k,j} ≥ 0` and Conditions 1–4 equivalence, step monotonicity
   `f_{k,j} ≤ f_{k+1, j+2}`, and strict positivity `f_{k,j} > 0` for `k = 4` and all `k ≥ 6`.
4. Forced self-duality and palindromy (`m` odd, `n` odd, or `m = n`), failure of log-concavity
   (`k ∈ {2, 3, 4}`) and real-rootedness (`k ∈ {1, 2, 3, 4}`) via proved Rolle/Newton inequalities,
   and impossibility of a `3 × 3` block-nonnegative matrix matching trace `[5]` and principal
   minor sum `[5]`.
5. Universal Thurston unique-minimal grading on arbitrary tileable Young diagrams, exact worked
   rectangles (`2 × 3`, `3 × 2`, `3 × 4`, `4 × 4`, `3 × 6`, `3 × 8`, asymmetric unimodal `4 × 6`),
   and the unconditionally non-unimodal `40`-square staircase `(8, 7, 6, 6, 6, 6, 1)` (`580`
   tilings, central dip `49, 48, 49`). Conjecture 6 (widths `m, n ≥ 4`) remains open.
-/

@[expose] public section

namespace DominoFlipsChallenge

open scoped BigOperators

/-! ### Core board, domino, tiling, flip, and sequence definitions -/

abbrev Board := Finset (ℕ × ℕ)

def isBlue (r c : ℕ) : Bool := (r + c) % 2 == 0

def rectBoard (m n : ℕ) : Board :=
  (Finset.range m).product (Finset.range n)

def youngBoard (parts : List ℕ) : Board :=
  (Finset.range parts.length).biUnion fun r =>
    (Finset.range (parts.getD r 0)).image fun c => (r, c)

def IsYoungBoard (B : Board) : Prop :=
  ∀ r c r' c' : ℕ, (r, c) ∈ B → r' ≤ r → c' ≤ c → (r', c') ∈ B

inductive Domino : Type
  | horiz (r c : ℕ)
  | vert (r c : ℕ)
  deriving DecidableEq

def Domino.cells : Domino → Finset (ℕ × ℕ)
  | Domino.horiz r c => {(r, c), (r, c + 1)}
  | Domino.vert r c => {(r, c), (r + 1, c)}

def Domino.vertWeight : Domino → ℤ
  | Domino.horiz _ _ => 0
  | Domino.vert r c => if isBlue r c then -(c : ℤ) else (c : ℤ)

def Domino.horizWeight : Domino → ℤ
  | Domino.horiz r c => if isBlue r c then (r : ℤ) else -(r : ℤ)
  | Domino.vert _ _ => 0

def Domino.transpose : Domino → Domino
  | Domino.horiz r c => Domino.vert c r
  | Domino.vert r c => Domino.horiz c r

structure Tiling (B : Board) : Type where
  doms : Finset Domino
  subset_board : ∀ d ∈ doms, d.cells ⊆ B
  pairwise_disjoint : (doms : Set Domino).PairwiseDisjoint Domino.cells
  biUnion_eq : doms.biUnion Domino.cells = B

def Tiling.psi {B : Board} (T : Tiling B) : ℤ :=
  ∑ d ∈ T.doms, d.vertWeight

def Tiling.totalHorizWeight {B : Board} (T : Tiling B) : ℤ :=
  ∑ d ∈ T.doms, d.horizWeight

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
  ∃ r c : ℕ, UpFlipAt B r c T₁ T₂

inductive UpFlipPath (B : Board) : ℕ → Tiling B → Tiling B → Prop
  | refl (T : Tiling B) : UpFlipPath B 0 T T
  | step {n : ℕ} {T₁ T₂ T₃ : Tiling B} :
      UpFlip B T₁ T₂ → UpFlipPath B n T₂ T₃ → UpFlipPath B (n + 1) T₁ T₃

def IsMinimalTiling (B : Board) (T : Tiling B) : Prop :=
  ∀ T' : Tiling B, ¬ UpFlip B T' T

def IsMaximalTiling (B : Board) (T : Tiling B) : Prop :=
  ∀ T' : Tiling B, ¬ UpFlip B T T'

def IsUnimodal (l : List ℕ) : Prop :=
  ∃ m : ℕ,
    (∀ i j (hj : j < l.length) (hij : i ≤ j), j ≤ m → l[i]'(lt_of_le_of_lt hij hj) ≤ l[j]) ∧
    (∀ i j (hj : j < l.length) (hij : i ≤ j), m ≤ i → l[j] ≤ l[i]'(lt_of_le_of_lt hij hj))

def IsSymmetric (l : List ℕ) : Prop :=
  l.reverse = l

def IsLogConcave (l : List ℕ) : Prop :=
  ∀ i (hi : i + 2 < l.length),
    l[i]'(Nat.lt_trans (Nat.lt_succ_self i) (Nat.lt_trans (Nat.lt_succ_self (i + 1)) hi)) *
      l[i + 2]'hi ≤
    l[i + 1]'(Nat.lt_trans (Nat.lt_succ_self (i + 1)) hi) *
      l[i + 1]'(Nat.lt_trans (Nat.lt_succ_self (i + 1)) hi)

noncomputable def tilingCount (B : Board) : ℕ :=
  Nat.card (Tiling B)

noncomputable def upFlipCount (B : Board) : ℕ :=
  Nat.card {p : Tiling B × Tiling B // UpFlip B p.1 p.2}

noncomputable def tilingRankCount (B : Board) (k : ℕ) : ℕ :=
  Nat.card {T : Tiling B //
    ∃ T₀ : Tiling B, (∀ T' : Tiling B, IsMinimalTiling B T' ↔ T' = T₀) ∧
      UpFlipPath B k T₀ T}

noncomputable def rankCountList (B : Board) (maxRank : ℕ) : List ℕ :=
  List.ofFn fun k : Fin (maxRank + 1) => tilingRankCount B k.val

noncomputable def rankPolyReal (B : Board) (maxRank : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (maxRank + 1),
    Polynomial.C (tilingRankCount B i : ℝ) * Polynomial.X ^ i

def staircase40 : Board :=
  youngBoard [8, 7, 6, 6, 6, 6, 1]

def DominoUnimodalityConjecture : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Even (m * n) →
    ∃ M : ℕ, (∀ k > M, tilingRankCount (rectBoard m n) k = 0) ∧
      IsUnimodal (rankCountList (rectBoard m n) M)

/-! ### Width-3 slice lattice `L_k`, hexagon poset `P_k`, Laurent polynomials, and UM-words -/

structure Tri : Type where
  val : Fin 3
  deriving DecidableEq

def Tri.neg : Tri := ⟨⟨0, Nat.zero_lt_succ 2⟩⟩
def Tri.zero : Tri := ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩⟩
def Tri.pos : Tri := ⟨⟨2, Nat.lt_succ_self 2⟩⟩

def Tri.toInt (t : Tri) : ℤ :=
  (t.val.val : ℤ) - 1

def IsWidth3Vec (k : ℕ) (v : Fin (2 * k - 1) → Tri) : Prop :=
  ∀ (i : ℕ) (hi : 2 * i + 2 < 2 * k - 1),
    v ⟨2 * i + 1, Nat.lt_of_succ_lt hi⟩ ≠ .zero →
      v ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_of_succ_lt hi)⟩ =
        v ⟨2 * i + 1, Nat.lt_of_succ_lt hi⟩ ∧
      v ⟨2 * i + 2, hi⟩ = v ⟨2 * i + 1, Nat.lt_of_succ_lt hi⟩

structure Width3Vec (k : ℕ) : Type where
  val : Fin (2 * k - 1) → Tri
  bond : IsWidth3Vec k val

def Width3Vec.le {k : ℕ} (v w : Width3Vec k) : Prop :=
  ∀ p : Fin (2 * k - 1), (v.val p).toInt ≤ (w.val p).toInt

def Width3Vec.lt {k : ℕ} (v w : Width3Vec k) : Prop :=
  Width3Vec.le v w ∧ v ≠ w

def Width3Vec.CovBy {k : ℕ} (v w : Width3Vec k) : Prop :=
  Width3Vec.lt v w ∧ ∀ u : Width3Vec k, ¬ (Width3Vec.lt v u ∧ Width3Vec.lt u w)

def Width3Vec.UnitStepUp {k : ℕ} (v w : Width3Vec k) : Prop :=
  ∃ p : Fin (2 * k - 1),
    (w.val p).toInt = (v.val p).toInt + 1 ∧
    ∀ q : Fin (2 * k - 1), q ≠ p → w.val q = v.val q

def Width3Vec.coordSum {k : ℕ} (v : Width3Vec k) : ℤ :=
  ∑ p : Fin (2 * k - 1), (v.val p).toInt

def crossRow {k : ℕ} (T : Tiling (rectBoard 3 (2 * k))) (x y : ℕ) : Bool :=
  match x with
  | 0 => false
  | x' + 1 => decide (Domino.horiz y x' ∈ T.doms)

def crossPat {k : ℕ} (T : Tiling (rectBoard 3 (2 * k))) (x : ℕ) : Bool × Bool × Bool :=
  (crossRow T x 0, crossRow T x 1, crossRow T x 2)

def evenPatToTri : Bool × Bool × Bool → Tri
  | (true, true, false) => .pos
  | (false, true, true) => .neg
  | _ => .zero

def oddPatToTri : Bool × Bool × Bool → Tri
  | (false, false, true) => .pos
  | (true, false, false) => .neg
  | _ => .zero

structure HexagonElem (k : ℕ) : Type where
  idx : Fin (2 * k - 1)
  top : Bool
  deriving DecidableEq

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

def hexLt {k : ℕ} (x y : HexagonElem k) : Prop :=
  hexLe x y ∧ x ≠ y

def hexCovBy {k : ℕ} (x y : HexagonElem k) : Prop :=
  hexLt x y ∧ ∀ z : HexagonElem k, ¬ (hexLt x z ∧ hexLt z y)

structure HexOrderIdeal (k : ℕ) : Type where
  elems : Finset (HexagonElem k)
  lower : ∀ x y : HexagonElem k, y ∈ elems → hexLe x y → x ∈ elems

abbrev LPoly := LaurentPolynomial ℤ

noncomputable def qPow (n : ℤ) : LPoly := LaurentPolynomial.T n

noncomputable def uPoly : LPoly := qPow 1 + qPow (-1)

noncomputable def cPoly : LPoly := qPow 2 + qPow 1 + qPow (-1) + qPow (-2)

noncomputable def blockPoly (j : ℕ) : LPoly :=
  ∑ s ∈ Finset.Icc (-(j : ℤ)) (j : ℤ), qPow s

def IsSymmLP (f : LPoly) : Prop :=
  ∀ s : ℤ, f.coeff (-s) = f.coeff s

def IsBlockNonneg (f : LPoly) : Prop :=
  ∃ (N : ℕ) (m : ℕ → ℕ), f = ∑ j ∈ Finset.range N, (m j : LPoly) * blockPoly j

noncomputable def evalOne : LPoly →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)

noncomputable def S : ℕ → LPoly
  | 0 => 1
  | k + 1 => ∑ᶠ v : Width3Vec (k + 1), qPow v.coordSum

noncomputable def D : ℕ → LPoly
  | 0 => 1
  | k + 1 => S (k + 1) - S k

noncomputable def V : ℕ → LPoly
  | 0 => 1
  | 1 => cPoly
  | n + 2 => cPoly * V (n + 1) - V n

noncomputable def Tmat : Matrix (Fin 3) (Fin 3) LPoly :=
  ![![1, 1, 1],
    ![qPow 1, qPow 1 + qPow 2, qPow 1],
    ![qPow (-1), qPow (-1), qPow (-1) + qPow (-2)]]

structure StepWord (m : ℕ) : Type where
  val : Fin m → Tri
  even_nonzero : ∀ p : Fin m, p.val % 2 = 0 → val p ≠ .zero

def StepWord.prefixHeight {m : ℕ} (y : StepWord m) (r : ℕ) : ℤ :=
  ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < r), (y.val i).toInt

def StepWord.endHeight {m : ℕ} (y : StepWord m) : ℤ :=
  y.prefixHeight m

def StepWord.Admissible {m : ℕ} (y : StepWord m) : Prop :=
  ∀ (p : ℕ) (hp : p + 1 < m),
    ¬ (y.val ⟨p, Nat.lt_of_succ_lt hp⟩ = .pos ∧ y.val ⟨p + 1, hp⟩ = .neg ∧ 0 ≤ y.prefixHeight p) ∧
    ¬ (y.val ⟨p, Nat.lt_of_succ_lt hp⟩ = .neg ∧ y.val ⟨p + 1, hp⟩ = .pos ∧ y.prefixHeight p ≤ -1)

def EventA {m : ℕ} (y : StepWord m) (p : ℕ) : Prop :=
  ∃ hp : p < m, p % 2 = 1 ∧ y.prefixHeight p = 0 ∧
    (y.val ⟨p, hp⟩ = .zero ∨ y.val ⟨p, hp⟩ = .neg)

def EventB {m : ℕ} (y : StepWord m) (p : ℕ) : Prop :=
  ∃ hp : p < m, p % 2 = 1 ∧ y.prefixHeight p = -1 ∧
    (y.val ⟨p, hp⟩ = .zero ∨ y.val ⟨p, hp⟩ = .pos)

def EventT {m : ℕ} (y : StepWord m) (p : ℕ) : Prop :=
  ∃ hp2 : p + 2 < m, p % 2 = 0 ∧ y.prefixHeight p = 0 ∧
    ((y.val ⟨p, Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_of_succ_lt hp2)⟩ = .neg ∧
      y.val ⟨p + 1, Nat.lt_of_succ_lt hp2⟩ = .neg ∧ y.val ⟨p + 2, hp2⟩ = .neg) ∨
     (y.val ⟨p, Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_of_succ_lt hp2)⟩ = .pos ∧
      y.val ⟨p + 1, Nat.lt_of_succ_lt hp2⟩ = .zero ∧ y.val ⟨p + 2, hp2⟩ = .pos))

def EventT' {m : ℕ} (y : StepWord m) (p : ℕ) : Prop :=
  ∃ h3 : 3 ≤ m, p = m - 2 ∧ p % 2 = 1 ∧ y.prefixHeight p = 1 ∧
    y.val ⟨m - 3, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) h3) (Nat.zero_lt_succ 2)⟩ = .neg ∧
    y.val ⟨m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) h3) Nat.zero_lt_one⟩ = .neg ∧
    (y.val ⟨m - 2, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) h3) (Nat.zero_lt_succ 1)⟩ = .neg ∨
     y.val ⟨m - 2, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) h3) (Nat.zero_lt_succ 1)⟩ = .zero)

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
    ¬ (y.val ⟨p, Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_of_succ_lt hp2)⟩ = .pos ∧
       y.val ⟨p + 1, Nat.lt_of_succ_lt hp2⟩ = .zero ∧ y.val ⟨p + 2, hp2⟩ = .pos)) ∧
  ¬ (y.endHeight = 0 ∧
     y.val ⟨2 * k', Nat.lt_add_of_pos_right (Nat.zero_lt_succ 2)⟩ = .neg ∧
     y.val ⟨2 * k' + 1, Nat.add_lt_add_left (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) (2 * k')⟩ = .zero ∧
     y.val ⟨2 * k' + 2, Nat.add_lt_add_left (Nat.lt_succ_self 2) (2 * k')⟩ = .neg)

abbrev UMWord (k : ℕ) := StepWord (2 * k - 1)

noncomputable def eventFreeCount (k j : ℕ) : ℕ :=
  Nat.card {y : UMWord k // y.Admissible ∧ y.EventFree ∧ y.endHeight = (j : ℤ)}

noncomputable def width3BlockMult (k j : ℕ) : ℕ :=
  (if j = 1 then 1 else 0) + ∑ i ∈ Finset.Icc 2 k, eventFreeCount i j

/-! ### Private bridging equivalences to `DominoFlips` -/

private lemma isBlue_eq : isBlue = DominoFlips.isBlue := rfl
private lemma rectBoard_eq : rectBoard = DominoFlips.rectBoard := rfl
private lemma youngBoard_eq : youngBoard = DominoFlips.youngBoard := rfl
private lemma isYoungBoard_eq : IsYoungBoard = DominoFlips.IsYoungBoard := rfl
private lemma isUnimodal_eq : IsUnimodal = DominoFlips.IsUnimodal := rfl
private lemma isSymmetric_eq : IsSymmetric = DominoFlips.IsSymmetric := rfl
private lemma isLogConcave_eq : IsLogConcave = DominoFlips.IsLogConcave := rfl
private lemma staircase40_eq : staircase40 = DominoFlips.staircase40 := rfl
private lemma qPow_eq : qPow = DominoFlips.qPow := rfl
private lemma uPoly_eq : uPoly = DominoFlips.uPoly := rfl
private lemma cPoly_eq : cPoly = DominoFlips.cPoly := rfl
private lemma blockPoly_eq : blockPoly = DominoFlips.blockPoly := rfl
private lemma isSymmLP_eq : IsSymmLP = DominoFlips.IsSymmLP := rfl
private lemma isBlockNonneg_eq : IsBlockNonneg = DominoFlips.IsBlockNonneg := rfl
private lemma evalOne_eq : evalOne = DominoFlips.evalOne := rfl
private lemma Tmat_eq : Tmat = DominoFlips.Tmat := rfl

private lemma V_eq (n : ℕ) : V n = DominoFlips.V n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      simp only [V, DominoFlips.V, cPoly_eq, ih (m + 1) (by omega), ih m (by omega)]

private def dominoTo : Domino → DominoFlips.Domino
  | .horiz r c => .horiz r c
  | .vert r c => .vert r c

private def dominoFrom : DominoFlips.Domino → Domino
  | .horiz r c => .horiz r c
  | .vert r c => .vert r c

private lemma dominoFrom_to (d : Domino) : dominoFrom (dominoTo d) = d := by cases d <;> rfl
private lemma dominoTo_from (d : DominoFlips.Domino) : dominoTo (dominoFrom d) = d := by cases d <;> rfl

private def dominoEquiv : Domino ≃ DominoFlips.Domino where
  toFun := dominoTo
  invFun := dominoFrom
  left_inv := dominoFrom_to
  right_inv := dominoTo_from

private lemma dominoTo_inj : Function.Injective dominoTo := dominoEquiv.injective

private lemma dominoTo_cells (d : Domino) : (dominoTo d).cells = d.cells := by
  cases d <;> rfl

private lemma dominoFrom_cells (d : DominoFlips.Domino) : (dominoFrom d).cells = d.cells := by
  cases d <;> rfl

private lemma dominoTo_vertWeight (d : Domino) : (dominoTo d).vertWeight = d.vertWeight := by
  cases d <;> rfl

private lemma dominoTo_horizWeight (d : Domino) : (dominoTo d).horizWeight = d.horizWeight := by
  cases d <;> rfl

private lemma dominoTo_transpose (d : Domino) :
    dominoTo d.transpose = (dominoTo d).transpose := by
  cases d <;> rfl

private lemma hPair_image (r c : ℕ) : (hPair r c).image dominoTo = DominoFlips.hPair r c := by
  ext d; simp [hPair, DominoFlips.hPair, dominoTo]

private lemma vPair_image (r c : ℕ) : (vPair r c).image dominoTo = DominoFlips.vPair r c := by
  ext d; simp [vPair, DominoFlips.vPair, dominoTo]

private def tilingTo {B : Board} (T : Tiling B) : DominoFlips.Tiling B where
  doms := T.doms.image dominoTo
  subset_board := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
    rw [dominoTo_cells]; exact T.subset_board a ha
  pairwise_disjoint := by
    intro d₁ hd₁ d₂ hd₂ hne
    simp only [Finset.mem_coe, Finset.mem_image] at hd₁ hd₂
    rcases hd₁ with ⟨a₁, ha₁, rfl⟩
    rcases hd₂ with ⟨a₂, ha₂, rfl⟩
    have hnea : a₁ ≠ a₂ := fun h => hne (congrArg dominoTo h)
    show Disjoint (dominoTo a₁).cells (dominoTo a₂).cells
    rw [dominoTo_cells, dominoTo_cells]
    exact T.pairwise_disjoint ha₁ ha₂ hnea
  biUnion_eq := by
    refine Eq.trans ?_ T.biUnion_eq
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hp⟩; rw [dominoTo_cells] at hp; exact ⟨a, ha, hp⟩
    · rintro ⟨a, ha, hp⟩; exact ⟨dominoTo a, ⟨a, ha, rfl⟩, by rw [dominoTo_cells]; exact hp⟩

private def tilingFrom {B : Board} (T : DominoFlips.Tiling B) : Tiling B where
  doms := T.doms.image dominoFrom
  subset_board := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
    rw [dominoFrom_cells]; exact T.subset_board a ha
  pairwise_disjoint := by
    intro d₁ hd₁ d₂ hd₂ hne
    simp only [Finset.mem_coe, Finset.mem_image] at hd₁ hd₂
    rcases hd₁ with ⟨a₁, ha₁, rfl⟩
    rcases hd₂ with ⟨a₂, ha₂, rfl⟩
    have hnea : a₁ ≠ a₂ := fun h => hne (congrArg dominoFrom h)
    show Disjoint (dominoFrom a₁).cells (dominoFrom a₂).cells
    rw [dominoFrom_cells, dominoFrom_cells]
    exact T.pairwise_disjoint ha₁ ha₂ hnea
  biUnion_eq := by
    refine Eq.trans ?_ T.biUnion_eq
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hp⟩; rw [dominoFrom_cells] at hp; exact ⟨a, ha, hp⟩
    · rintro ⟨a, ha, hp⟩; exact ⟨dominoFrom a, ⟨a, ha, rfl⟩, by rw [dominoFrom_cells]; exact hp⟩

private lemma tilingFrom_to {B : Board} (T : Tiling B) : tilingFrom (tilingTo T) = T := by
  cases T with | mk doms sb pd bu =>
  simp only [tilingFrom, tilingTo, Tiling.mk.injEq]
  ext d
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa only [dominoFrom_to] using ha
  · intro hd; exact ⟨dominoTo d, ⟨d, hd, rfl⟩, dominoFrom_to d⟩

private lemma tilingTo_from {B : Board} (T : DominoFlips.Tiling B) : tilingTo (tilingFrom T) = T := by
  apply DominoFlips.Tiling.ext
  change (T.doms.image dominoFrom).image dominoTo = T.doms
  ext d
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa only [dominoTo_from] using ha
  · intro hd; exact ⟨dominoFrom d, ⟨d, hd, rfl⟩, dominoTo_from d⟩

private def tilingEquiv (B : Board) : Tiling B ≃ DominoFlips.Tiling B where
  toFun := tilingTo
  invFun := tilingFrom
  left_inv := tilingFrom_to
  right_inv := tilingTo_from

private lemma tilingTo_psi {B : Board} (T : Tiling B) : (tilingTo T).psi = T.psi := by
  unfold DominoFlips.Tiling.psi Tiling.psi tilingTo
  rw [Finset.sum_image (fun a _ b _ h => dominoTo_inj h)]
  exact Finset.sum_congr rfl fun d _ => dominoTo_vertWeight d

private lemma tilingTo_totalHorizWeight {B : Board} (T : Tiling B) :
    (tilingTo T).totalHorizWeight = T.totalHorizWeight := by
  unfold DominoFlips.Tiling.totalHorizWeight Tiling.totalHorizWeight tilingTo
  rw [Finset.sum_image (fun a _ b _ h => dominoTo_inj h)]
  exact Finset.sum_congr rfl fun d _ => dominoTo_horizWeight d

private lemma image_sdiff_dominoTo (s t : Finset Domino) :
    (s \ t).image dominoTo = s.image dominoTo \ t.image dominoTo := by
  ext d
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨a, ⟨has, hat⟩, rfl⟩
    exact ⟨⟨a, has, rfl⟩, fun ⟨b, hbt, hba⟩ => hat (dominoTo_inj hba ▸ hbt)⟩
  · rintro ⟨⟨a, has, rfl⟩, hnot⟩
    exact ⟨a, ⟨has, fun hat => hnot ⟨a, hat, rfl⟩⟩, rfl⟩

private lemma upFlipAt_iff {B : Board} {r c : ℕ} {T₁ T₂ : Tiling B} :
    UpFlipAt B r c T₁ T₂ ↔ DominoFlips.UpFlipAt B r c (tilingTo T₁) (tilingTo T₂) := by
  unfold UpFlipAt DominoFlips.UpFlipAt
  rw [isBlue_eq]
  have himg_sub : ∀ s t : Finset Domino,
      s.image dominoTo ⊆ t.image dominoTo ↔ s ⊆ t := fun s t =>
    Finset.image_subset_image_iff dominoTo_inj
  have himg_eq : ∀ s t : Finset Domino,
      s.image dominoTo = t.image dominoTo ↔ s = t := fun s t =>
    (Finset.image_injective dominoTo_inj).eq_iff
  split_ifs with hb
  · change hPair r c ⊆ T₁.doms ∧ T₂.doms = (T₁.doms \ hPair r c) ∪ vPair r c ↔
      DominoFlips.hPair r c ⊆ T₁.doms.image dominoTo ∧
      T₂.doms.image dominoTo = (T₁.doms.image dominoTo \ DominoFlips.hPair r c) ∪ DominoFlips.vPair r c
    rw [← hPair_image, ← vPair_image, himg_sub, ← image_sdiff_dominoTo, ← Finset.image_union, himg_eq]
  · change vPair r c ⊆ T₁.doms ∧ T₂.doms = (T₁.doms \ vPair r c) ∪ hPair r c ↔
      DominoFlips.vPair r c ⊆ T₁.doms.image dominoTo ∧
      T₂.doms.image dominoTo = (T₁.doms.image dominoTo \ DominoFlips.vPair r c) ∪ DominoFlips.hPair r c
    rw [← hPair_image, ← vPair_image, himg_sub, ← image_sdiff_dominoTo, ← Finset.image_union, himg_eq]

private lemma upFlip_iff {B : Board} {T₁ T₂ : Tiling B} :
    UpFlip B T₁ T₂ ↔ DominoFlips.UpFlip B (tilingTo T₁) (tilingTo T₂) :=
  exists_congr fun _ => exists_congr fun _ => upFlipAt_iff

private lemma upFlipPath_iff {B : Board} {n : ℕ} {T₁ T₂ : Tiling B} :
    UpFlipPath B n T₁ T₂ ↔ DominoFlips.UpFlipPath B n (tilingTo T₁) (tilingTo T₂) := by
  constructor
  · intro h
    induction h with
    | refl => exact DominoFlips.UpFlipPath.refl _
    | step hs _ ih => exact DominoFlips.UpFlipPath.step (upFlip_iff.mp hs) ih
  · intro h
    generalize hA : tilingTo T₁ = A at h
    generalize hC : tilingTo T₂ = C at h
    induction h generalizing T₁ T₂ with
    | refl =>
      have : T₁ = T₂ := (tilingEquiv B).injective (hA.trans hC.symm)
      subst this; exact UpFlipPath.refl _
    | @step m X Y Z hs _ ih =>
      subst hA
      have hstep : UpFlip B T₁ (tilingFrom Y) := by
        rw [upFlip_iff, tilingTo_from]; exact hs
      exact UpFlipPath.step hstep (ih (tilingTo_from Y) hC)

private lemma isMinimalTiling_iff {B : Board} {T : Tiling B} :
    IsMinimalTiling B T ↔ DominoFlips.IsMinimalTiling B (tilingTo T) := by
  unfold IsMinimalTiling DominoFlips.IsMinimalTiling
  constructor
  · intro h T' hup
    apply h (tilingFrom T')
    rw [upFlip_iff, tilingTo_from]; exact hup
  · intro h T' hup
    exact h (tilingTo T') (upFlip_iff.mp hup)

private lemma isMaximalTiling_iff {B : Board} {T : Tiling B} :
    IsMaximalTiling B T ↔ DominoFlips.IsMaximalTiling B (tilingTo T) := by
  unfold IsMaximalTiling DominoFlips.IsMaximalTiling
  constructor
  · intro h T' hup
    apply h (tilingFrom T')
    rw [upFlip_iff, tilingTo_from]; exact hup
  · intro h T' hup
    exact h (tilingTo T') (upFlip_iff.mp hup)

private lemma tilingCount_eq (B : Board) :
    tilingCount B = Fintype.card (DominoFlips.Tiling B) := by
  unfold tilingCount
  rw [Nat.card_congr (tilingEquiv B), Nat.card_eq_fintype_card]

private lemma upFlipCount_eq (B : Board) :
    upFlipCount B = DominoFlips.upFlipCount B := by
  classical
  unfold upFlipCount DominoFlips.upFlipCount
  have heq : {p : Tiling B × Tiling B // UpFlip B p.1 p.2} ≃
      {p : DominoFlips.Tiling B × DominoFlips.Tiling B // DominoFlips.UpFlip B p.1 p.2} :=
    Equiv.subtypeEquiv (Equiv.prodCongr (tilingEquiv B) (tilingEquiv B)) fun p => upFlip_iff
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma tilingRankCount_eq (B : Board) (k : ℕ) :
    tilingRankCount B k = DominoFlips.tilingRankCount B k := by
  classical
  unfold tilingRankCount DominoFlips.tilingRankCount
  have heq : {T : Tiling B // ∃ T₀ : Tiling B, (∀ T', IsMinimalTiling B T' ↔ T' = T₀) ∧ UpFlipPath B k T₀ T} ≃
      {T : DominoFlips.Tiling B // ∃ T₀ : DominoFlips.Tiling B,
        (∀ T', DominoFlips.IsMinimalTiling B T' ↔ T' = T₀) ∧ DominoFlips.UpFlipPath B k T₀ T} :=
    Equiv.subtypeEquiv (tilingEquiv B) fun T => by
      dsimp only [tilingEquiv, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨T₀, huniq, hpath⟩
        refine ⟨tilingTo T₀, fun T' => ?_, upFlipPath_iff.mp hpath⟩
        have h1 := huniq (tilingFrom T')
        rw [isMinimalTiling_iff, tilingTo_from] at h1
        rw [h1]
        exact ⟨fun h => by rw [← tilingTo_from T', h], fun h => by rw [h, tilingFrom_to]⟩
      · rintro ⟨T₀, huniq, hpath⟩
        refine ⟨tilingFrom T₀, fun T' => ?_, ?_⟩
        · rw [isMinimalTiling_iff, huniq (tilingTo T')]
          exact ⟨fun h => by rw [← tilingFrom_to T', h], fun h => by rw [h, tilingTo_from]⟩
        · rw [upFlipPath_iff, tilingTo_from]; exact hpath
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma rankCountList_eq (B : Board) (M : ℕ) :
    rankCountList B M = DominoFlips.rankCountList B M := by
  unfold rankCountList DominoFlips.rankCountList
  congr 1; ext k; exact tilingRankCount_eq B k.val

private lemma rankPolyReal_eq (B : Board) (M : ℕ) :
    rankPolyReal B M = DominoFlips.rankPolyReal B M := by
  unfold rankPolyReal DominoFlips.rankPolyReal
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tilingRankCount_eq]

private def triTo (t : Tri) : DominoFlips.Tri :=
  match t.val.val with
  | 0 => .neg
  | 1 => .zero
  | _ => .pos

private def triFrom : DominoFlips.Tri → Tri
  | .neg => .neg
  | .zero => .zero
  | .pos => .pos

private lemma triFrom_to (t : Tri) : triFrom (triTo t) = t := by
  rcases t with ⟨⟨v, hv⟩⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl | rfl | rfl <;> rfl

private lemma triTo_from (t : DominoFlips.Tri) : triTo (triFrom t) = t := by cases t <;> rfl

private def triEquiv : Tri ≃ DominoFlips.Tri where
  toFun := triTo
  invFun := triFrom
  left_inv := triFrom_to
  right_inv := triTo_from

private lemma triTo_inj : Function.Injective triTo := triEquiv.injective

private lemma triTo_toInt (t : Tri) : (triTo t).toInt = t.toInt := by
  rcases t with ⟨⟨v, hv⟩⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl | rfl | rfl <;> rfl

private def vecTo {k : ℕ} (v : Width3Vec k) : DominoFlips.Width3Vec k where
  val := fun p => triTo (v.val p)
  bond := fun i hi hne => by
    have hne' : v.val ⟨2 * i + 1, by omega⟩ ≠ .zero := fun h => hne (by dsimp only; rw [h]; rfl)
    have hb := v.bond i hi hne'
    exact ⟨congrArg triTo hb.1, congrArg triTo hb.2⟩

private def vecFrom {k : ℕ} (v : DominoFlips.Width3Vec k) : Width3Vec k where
  val := fun p => triFrom (v.val p)
  bond := fun i hi hne => by
    have hne' : v.val ⟨2 * i + 1, by omega⟩ ≠ .zero := fun h => hne (by simp [h, triFrom])
    have hb := v.bond i hi hne'
    exact ⟨congrArg triFrom hb.1, congrArg triFrom hb.2⟩

private lemma vecFrom_to {k : ℕ} (v : Width3Vec k) : vecFrom (vecTo v) = v := by
  cases v; simp only [vecFrom, vecTo, Width3Vec.mk.injEq]; ext p; exact triFrom_to _

private lemma vecTo_from {k : ℕ} (v : DominoFlips.Width3Vec k) : vecTo (vecFrom v) = v := by
  apply DominoFlips.Width3Vec.ext; intro p; exact triTo_from _

private def vecEquiv (k : ℕ) : Width3Vec k ≃ DominoFlips.Width3Vec k where
  toFun := vecTo
  invFun := vecFrom
  left_inv := vecFrom_to
  right_inv := vecTo_from

private lemma vecTo_inj {k : ℕ} : Function.Injective (@vecTo k) := (vecEquiv k).injective

private lemma vecTo_coordSum {k : ℕ} (v : Width3Vec k) : (vecTo v).coordSum = v.coordSum := by
  unfold DominoFlips.Width3Vec.coordSum Width3Vec.coordSum vecTo
  exact Finset.sum_congr rfl fun p _ => triTo_toInt _

private lemma vecLe_iff {k : ℕ} {v w : Width3Vec k} :
    Width3Vec.le v w ↔ vecTo v ≤ vecTo w := by
  change (∀ p, (v.val p).toInt ≤ (w.val p).toInt) ↔ ∀ p, (vecTo v).val p ≤ (vecTo w).val p
  refine forall_congr' fun p => ?_
  rw [DominoFlips.Tri.le_iff_toInt_le]
  simp [vecTo, triTo_toInt]

private lemma vecLt_iff {k : ℕ} {v w : Width3Vec k} :
    Width3Vec.lt v w ↔ vecTo v < vecTo w := by
  unfold Width3Vec.lt
  rw [lt_iff_le_and_ne, vecLe_iff, vecTo_inj.ne_iff]

private lemma vecCovBy_iff {k : ℕ} {v w : Width3Vec k} :
    Width3Vec.CovBy v w ↔ vecTo v ⋖ vecTo w := by
  unfold Width3Vec.CovBy
  constructor
  · rintro ⟨hlt, hno⟩
    refine ⟨vecLt_iff.mp hlt, fun u hvu huw => hno (vecFrom u) ?_⟩
    rw [vecLt_iff, vecLt_iff, vecTo_from]
    exact ⟨hvu, huw⟩
  · rintro ⟨hlt, hcov⟩
    refine ⟨vecLt_iff.mpr hlt, fun u ⟨h1, h2⟩ => hcov (vecLt_iff.mp h1) (vecLt_iff.mp h2)⟩

private lemma unitStepUp_iff {k : ℕ} {v w : Width3Vec k} :
    Width3Vec.UnitStepUp v w ↔ DominoFlips.Width3Vec.UnitStepUp (vecTo v) (vecTo w) := by
  unfold Width3Vec.UnitStepUp DominoFlips.Width3Vec.UnitStepUp
  refine exists_congr fun p => ?_
  simp only [vecTo, triTo_toInt, triTo_inj.eq_iff]

private lemma crossRow_eq {k : ℕ} (T : Tiling (rectBoard 3 (2 * k))) (x y : ℕ) :
    crossRow T x y = DominoFlips.crossRow (tilingTo T) x y := by
  cases x with
  | zero => rfl
  | succ x' =>
    unfold crossRow DominoFlips.crossRow tilingTo
    simp only [decide_eq_decide]
    exact ⟨fun h => Finset.mem_image.mpr ⟨Domino.horiz y x', h, rfl⟩,
      fun h => by
        rcases Finset.mem_image.mp h with ⟨d, hd, hEq⟩
        have : d = Domino.horiz y x' := dominoEquiv.injective hEq
        exact this ▸ hd⟩

private lemma crossPat_eq {k : ℕ} (T : Tiling (rectBoard 3 (2 * k))) (x : ℕ) :
    crossPat T x = DominoFlips.crossPat (tilingTo T) x := by
  unfold crossPat DominoFlips.crossPat
  rw [crossRow_eq, crossRow_eq, crossRow_eq]

private lemma triTo_oddPatToTri (p : Bool × Bool × Bool) :
    triTo (oddPatToTri p) = DominoFlips.oddPatToTri p := by
  rcases p with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl

private lemma triTo_evenPatToTri (p : Bool × Bool × Bool) :
    triTo (evenPatToTri p) = DominoFlips.evenPatToTri p := by
  rcases p with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl

private def hexTo {k : ℕ} (x : HexagonElem k) : DominoFlips.HexagonElem k :=
  ⟨x.idx, x.top⟩

private def hexFrom {k : ℕ} (x : DominoFlips.HexagonElem k) : HexagonElem k :=
  ⟨x.idx, x.top⟩

private lemma hexFrom_to {k : ℕ} (x : HexagonElem k) : hexFrom (hexTo x) = x := by cases x; rfl
private lemma hexTo_from {k : ℕ} (x : DominoFlips.HexagonElem k) : hexTo (hexFrom x) = x := by cases x; rfl

private def hexEquiv (k : ℕ) : HexagonElem k ≃ DominoFlips.HexagonElem k where
  toFun := hexTo
  invFun := hexFrom
  left_inv := hexFrom_to
  right_inv := hexTo_from

private lemma hexTo_inj {k : ℕ} : Function.Injective (@hexTo k) := (hexEquiv k).injective
private lemma hexFrom_inj {k : ℕ} : Function.Injective (@hexFrom k) := (hexEquiv k).symm.injective

private lemma hexLe_iff {k : ℕ} {x y : HexagonElem k} :
    hexLe x y ↔ hexTo x ≤ hexTo y := by
  change hexLe x y ↔ DominoFlips.hexLe (hexTo x) (hexTo y)
  unfold hexLe DominoFlips.hexLe hexTo
  cases x; cases y; simp

private lemma hexLt_iff {k : ℕ} {x y : HexagonElem k} :
    hexLt x y ↔ hexTo x < hexTo y := by
  unfold hexLt
  rw [lt_iff_le_and_ne, hexLe_iff, hexTo_inj.ne_iff]

private lemma hexCovBy_iff {k : ℕ} {x y : HexagonElem k} :
    hexCovBy x y ↔ hexTo x ⋖ hexTo y := by
  unfold hexCovBy
  constructor
  · rintro ⟨hlt, hno⟩
    refine ⟨hexLt_iff.mp hlt, fun z hxz hzy => hno (hexFrom z) ?_⟩
    rw [hexLt_iff, hexLt_iff, hexTo_from]
    exact ⟨hxz, hzy⟩
  · rintro ⟨hlt, hcov⟩
    refine ⟨hexLt_iff.mpr hlt, fun z ⟨h1, h2⟩ => hcov (hexLt_iff.mp h1) (hexLt_iff.mp h2)⟩

private def idealTo {k : ℕ} (I : HexOrderIdeal k) : DominoFlips.HexOrderIdeal k where
  elems := I.elems.image hexTo
  lower := fun x y hy hle => by
    rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
    refine Finset.mem_image.mpr ⟨hexFrom x, I.lower (hexFrom x) y' hy' ?_, hexTo_from x⟩
    rw [hexLe_iff, hexTo_from]; exact hle

private def idealFrom {k : ℕ} (I : DominoFlips.HexOrderIdeal k) : HexOrderIdeal k where
  elems := I.elems.image hexFrom
  lower := fun x y hy hle => by
    rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
    refine Finset.mem_image.mpr ⟨hexTo x, I.lower (hexTo x) y' hy' ?_, hexFrom_to x⟩
    have hle' := hexLe_iff.mp hle
    rw [hexTo_from] at hle'; exact hle'

private def idealEquiv (k : ℕ) : HexOrderIdeal k ≃ DominoFlips.HexOrderIdeal k where
  toFun := idealTo
  invFun := idealFrom
  left_inv := fun I => by
    cases I with | mk elems lower =>
    simp only [idealFrom, idealTo, HexOrderIdeal.mk.injEq]
    ext x; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa only [hexFrom_to] using ha
    · intro hx; exact ⟨hexTo x, ⟨x, hx, rfl⟩, hexFrom_to x⟩
  right_inv := fun I => by
    apply DominoFlips.HexOrderIdeal.ext
    change (I.elems.image hexFrom).image hexTo = I.elems
    ext x; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa only [hexTo_from] using ha
    · intro hx; exact ⟨hexFrom x, ⟨x, hx, rfl⟩, hexTo_from x⟩

private lemma S_eq (k : ℕ) : S k = DominoFlips.S k := by
  cases k with
  | zero => rfl
  | succ k' =>
    change ∑ᶠ v : Width3Vec (k' + 1), qPow v.coordSum = ∑ v : DominoFlips.Width3Vec (k' + 1), DominoFlips.qPow v.coordSum
    let _ : Fintype (Width3Vec (k' + 1)) := Fintype.ofEquiv _ (vecEquiv (k' + 1)).symm
    rw [finsum_eq_sum_of_fintype]
    exact Fintype.sum_equiv (vecEquiv (k' + 1)) _ _ fun v => by
      simp [vecEquiv, qPow_eq, vecTo_coordSum]

private lemma D_eq (k : ℕ) : D k = DominoFlips.D k := by
  cases k with
  | zero => rfl
  | succ k' => simp only [D, DominoFlips.D, S_eq]

private def stepWordTo {m : ℕ} (y : StepWord m) : DominoFlips.StepWord m where
  val := fun p => triTo (y.val p)
  even_nonzero := fun p hp h0 => y.even_nonzero p hp (by
    have : triTo (y.val p) = triTo .zero := h0
    exact triTo_inj this)

private def stepWordFrom {m : ℕ} (y : DominoFlips.StepWord m) : StepWord m where
  val := fun p => triFrom (y.val p)
  even_nonzero := fun p hp h0 => y.even_nonzero p hp (by
    have : triFrom (y.val p) = triFrom .zero := h0
    exact triEquiv.symm.injective this)

private def stepWordEquiv (m : ℕ) : StepWord m ≃ DominoFlips.StepWord m where
  toFun := stepWordTo
  invFun := stepWordFrom
  left_inv := fun y => by cases y; simp only [stepWordFrom, stepWordTo, StepWord.mk.injEq]; ext p; exact triFrom_to _
  right_inv := fun y => by apply DominoFlips.StepWord.ext; ext p; exact triTo_from _

private lemma stepWordTo_prefixHeight {m : ℕ} (y : StepWord m) (r : ℕ) :
    (stepWordTo y).prefixHeight r = y.prefixHeight r := by
  unfold DominoFlips.StepWord.prefixHeight StepWord.prefixHeight stepWordTo
  exact Finset.sum_congr rfl fun i _ => triTo_toInt _

private lemma stepWordTo_endHeight {m : ℕ} (y : StepWord m) :
    (stepWordTo y).endHeight = y.endHeight :=
  stepWordTo_prefixHeight y m

private lemma admissible_iff {m : ℕ} (y : StepWord m) :
    y.Admissible ↔ (stepWordTo y).Admissible := by
  unfold StepWord.Admissible DominoFlips.StepWord.Admissible
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  have h0 : ∀ q : Fin m, (stepWordTo y).val q = .pos ↔ y.val q = .pos := fun q =>
    ⟨fun h => triEquiv.injective h, fun h => congrArg triTo h⟩
  have h1 : ∀ q : Fin m, (stepWordTo y).val q = .neg ↔ y.val q = .neg := fun q =>
    ⟨fun h => triEquiv.injective h, fun h => congrArg triTo h⟩
  simp only [h0, h1, stepWordTo_prefixHeight]

private lemma eventFree_iff {m : ℕ} (y : StepWord m) :
    y.EventFree ↔ (stepWordTo y).EventFree := by
  have hpos : ∀ q : Fin m, (stepWordTo y).val q = .pos ↔ y.val q = .pos := fun q =>
    ⟨fun h => triEquiv.injective h, fun h => congrArg triTo h⟩
  have hneg : ∀ q : Fin m, (stepWordTo y).val q = .neg ↔ y.val q = .neg := fun q =>
    ⟨fun h => triEquiv.injective h, fun h => congrArg triTo h⟩
  have hzero : ∀ q : Fin m, (stepWordTo y).val q = .zero ↔ y.val q = .zero := fun q =>
    ⟨fun h => triEquiv.injective h, fun h => congrArg triTo h⟩
  unfold StepWord.EventFree DominoFlips.StepWord.EventFree
  refine forall_congr' fun p => forall_congr' fun _ => not_congr ?_
  unfold HasEvent DominoFlips.HasEvent EventA DominoFlips.EventA EventB DominoFlips.EventB
    EventT DominoFlips.EventT EventT' DominoFlips.EventT'
  simp only [hpos, hneg, hzero, stepWordTo_prefixHeight]

private lemma satisfiesCond14_iff {k' : ℕ} (y : StepWord (2 * k' + 3)) :
    y.SatisfiesCond14 ↔ (stepWordTo y).SatisfiesCond14 := by
  have hpos : ∀ q : Fin (2 * k' + 3), (stepWordTo y).val q = .pos ↔ y.val q = .pos := fun q =>
    ⟨fun h => triEquiv.injective h, fun h => congrArg triTo h⟩
  have hneg : ∀ q : Fin (2 * k' + 3), (stepWordTo y).val q = .neg ↔ y.val q = .neg := fun q =>
    ⟨fun h => triEquiv.injective h, fun h => congrArg triTo h⟩
  have hzero : ∀ q : Fin (2 * k' + 3), (stepWordTo y).val q = .zero ↔ y.val q = .zero := fun q =>
    ⟨fun h => triEquiv.injective h, fun h => congrArg triTo h⟩
  unfold StepWord.SatisfiesCond14 DominoFlips.StepWord.SatisfiesCond14
  simp only [hpos, hneg, hzero, stepWordTo_prefixHeight, stepWordTo_endHeight]

private lemma eventFreeCount_eq (k j : ℕ) :
    eventFreeCount k j = DominoFlips.eventFreeCount k j := by
  classical
  unfold eventFreeCount DominoFlips.eventFreeCount UMWord DominoFlips.UMWord
  have heq : {y : StepWord (2 * k - 1) // y.Admissible ∧ y.EventFree ∧ y.endHeight = (j : ℤ)} ≃
      {y : DominoFlips.StepWord (2 * k - 1) // y.Admissible ∧ y.EventFree ∧ y.endHeight = (j : ℤ)} :=
    Equiv.subtypeEquiv (stepWordEquiv (2 * k - 1)) fun y => by
      dsimp only [stepWordEquiv, Equiv.coe_fn_mk]
      simp only [admissible_iff, eventFree_iff, stepWordTo_endHeight]
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma width3BlockMult_eq (k j : ℕ) :
    width3BlockMult k j = DominoFlips.width3BlockMult k j := by
  unfold width3BlockMult DominoFlips.width3BlockMult
  congr 1; exact Finset.sum_congr rfl fun i _ => eventFreeCount_eq i j

/-! ### 1. Sanity witnesses, board, domino, flip, and sequence lemmas -/

theorem sanity_isBlue_origin : isBlue 0 0 = true :=
  DominoFlips.sanity_isBlue_origin

theorem sanity_isBlue_0_1 : isBlue 0 1 = false :=
  DominoFlips.sanity_isBlue_0_1

theorem sanity_vertWeight_0_1 : (Domino.vert 0 1).vertWeight = 1 :=
  DominoFlips.sanity_vertWeight_0_1

theorem sanity_rect_3x4_rank3 : tilingRankCount (rectBoard 3 4) 3 = 3 := by
  rw [tilingRankCount_eq]; exact DominoFlips.sanity_rect_3x4_rank3

theorem sanity_staircase40_rank13 : tilingRankCount staircase40 13 = 48 := by
  rw [tilingRankCount_eq]; exact DominoFlips.sanity_staircase40_rank13

theorem isBlue_iff (r c : ℕ) : isBlue r c = true ↔ (r + c) % 2 = 0 :=
  DominoFlips.isBlue_iff r c

theorem isBlue_swap (r c : ℕ) : isBlue c r = isBlue r c :=
  DominoFlips.isBlue_swap r c

theorem mem_rectBoard {m n r c : ℕ} : (r, c) ∈ rectBoard m n ↔ r < m ∧ c < n :=
  DominoFlips.mem_rectBoard

theorem card_rectBoard (m n : ℕ) : (rectBoard m n).card = m * n :=
  DominoFlips.card_rectBoard m n

theorem isYoungBoard_rectBoard (m n : ℕ) : IsYoungBoard (rectBoard m n) :=
  DominoFlips.isYoungBoard_rectBoard m n

theorem domino_card_cells (d : Domino) : d.cells.card = 2 := by
  rw [← dominoTo_cells]; exact DominoFlips.Domino.card_cells (dominoTo d)

theorem domino_cells_injective : Function.Injective Domino.cells := fun a b h => by
  have h' : (dominoTo a).cells = (dominoTo b).cells := by rw [dominoTo_cells, dominoTo_cells, h]
  exact dominoEquiv.injective (DominoFlips.Domino.cells_injective h')

theorem domino_transpose_transpose (d : Domino) : d.transpose.transpose = d := by
  cases d <;> rfl

theorem tiling_card_doms_mul_two {B : Board} (T : Tiling B) : 2 * T.doms.card = B.card := by
  have h := DominoFlips.Tiling.card_doms_mul_two (tilingTo T)
  change 2 * (T.doms.image dominoTo).card = B.card at h
  rw [Finset.card_image_of_injective _ dominoTo_inj] at h
  exact h

theorem rectBoard_odd_isEmpty {m n : ℕ} (hodd : Odd (m * n)) :
    IsEmpty (Tiling (rectBoard m n)) :=
  (tilingEquiv (rectBoard m n)).isEmpty_congr.mpr (DominoFlips.rectBoard_odd_isEmpty hodd)

theorem rectBoard_3_odd_isEmpty (k : ℕ) :
    IsEmpty (Tiling (rectBoard 3 (2 * k + 1))) :=
  (tilingEquiv _).isEmpty_congr.mpr (DominoFlips.rectBoard_3_odd_isEmpty k)

theorem upFlip_psi {B : Board} {T₁ T₂ : Tiling B} (h : UpFlip B T₁ T₂) :
    T₂.psi = T₁.psi + 1 := by
  rw [← tilingTo_psi T₁, ← tilingTo_psi T₂]
  exact DominoFlips.upFlip_psi (upFlip_iff.mp h)

theorem upFlip_totalHorizWeight {B : Board} {T₁ T₂ : Tiling B} (h : UpFlip B T₁ T₂) :
    T₂.totalHorizWeight = T₁.totalHorizWeight + 1 := by
  rw [← tilingTo_totalHorizWeight T₁, ← tilingTo_totalHorizWeight T₂]
  exact DominoFlips.upFlip_totalHorizWeight (upFlip_iff.mp h)

theorem upFlipPath_psi {B : Board} {n : ℕ} {T₁ T₂ : Tiling B} (h : UpFlipPath B n T₁ T₂) :
    T₂.psi = T₁.psi + (n : ℤ) := by
  rw [← tilingTo_psi T₁, ← tilingTo_psi T₂]
  exact DominoFlips.upFlipPath_psi (upFlipPath_iff.mp h)

theorem upFlipPath_length_unique {B : Board} {m n : ℕ} {T₁ T₂ : Tiling B}
    (h1 : UpFlipPath B m T₁ T₂) (h2 : UpFlipPath B n T₁ T₂) : m = n :=
  DominoFlips.upFlipPath_length_unique (upFlipPath_iff.mp h1) (upFlipPath_iff.mp h2)

theorem upFlipPath_acyclic {B : Board} {n : ℕ} {T : Tiling B} (h : UpFlipPath B n T T) :
    n = 0 :=
  DominoFlips.upFlipPath_acyclic (upFlipPath_iff.mp h)

theorem isUnimodal_iff_no_dip (l : List ℕ) :
    IsUnimodal l ↔
      ¬ ∃ (i j k : ℕ) (hk : k < l.length) (hij : i < j) (hjk : j < k),
        l[j]'(lt_trans hjk hk) < l[i]'(lt_trans hij (lt_trans hjk hk)) ∧
        l[j]'(lt_trans hjk hk) < l[k] :=
  DominoFlips.isUnimodal_iff_no_dip l

theorem isUnimodal_reverse {l : List ℕ} (h : IsUnimodal l) : IsUnimodal l.reverse :=
  DominoFlips.isUnimodal_reverse h

/-! ### 2. Universal Thurston grading on Young diagrams -/

theorem young_unique_minimal_and_graded {B : Board} (hY : IsYoungBoard B)
    (hne : Nonempty (Tiling B)) :
    ∃ T₀ : Tiling B,
      IsMinimalTiling B T₀ ∧
      (∀ T : Tiling B, IsMinimalTiling B T ↔ T = T₀) ∧
      (∀ T : Tiling B, ∃! n : ℕ, UpFlipPath B n T₀ T) ∧
      (∀ T : Tiling B, UpFlipPath B (T.psi - T₀.psi).toNat T₀ T ∧ T₀.psi ≤ T.psi) := by
  have hne' : Nonempty (DominoFlips.Tiling B) := ⟨tilingTo hne.some⟩
  rcases DominoFlips.young_unique_minimal_and_graded hY hne' with ⟨T₀, hmin, huniq, hpath, hpsi⟩
  refine ⟨tilingFrom T₀, ?_, ?_, ?_, ?_⟩
  · rw [isMinimalTiling_iff, tilingTo_from]; exact hmin
  · intro T
    rw [isMinimalTiling_iff, huniq (tilingTo T)]
    exact ⟨fun h => by rw [← tilingFrom_to T, h], fun h => by rw [h, tilingTo_from]⟩
  · intro T
    rcases hpath (tilingTo T) with ⟨n, hn, hnu⟩
    refine ⟨n, ?_, fun m hm => hnu m ?_⟩
    · dsimp only; rw [upFlipPath_iff, tilingTo_from]; exact hn
    · dsimp only at hm; rw [upFlipPath_iff, tilingTo_from] at hm; exact hm
  · intro T
    have hp := hpsi (tilingTo T)
    rw [upFlipPath_iff, tilingTo_from, ← tilingTo_psi T, ← tilingTo_psi (tilingFrom T₀), tilingTo_from]
    exact hp

theorem tilingRankCount_eq_card_psi {B : Board} (hY : IsYoungBoard B) {T₀ : Tiling B}
    (hT₀ : IsMinimalTiling B T₀) (k : ℕ) :
    tilingRankCount B k = Nat.card {T : Tiling B // T.psi = T₀.psi + (k : ℤ)} := by
  classical
  rw [tilingRankCount_eq, DominoFlips.tilingRankCount_eq_card_psi hY (isMinimalTiling_iff.mp hT₀) k]
  have heq : {T : Tiling B // T.psi = T₀.psi + (k : ℤ)} ≃
      {T : DominoFlips.Tiling B // T.psi = (tilingTo T₀).psi + (k : ℤ)} :=
    Equiv.subtypeEquiv (tilingEquiv B) fun T => by
      dsimp only [tilingEquiv, Equiv.coe_fn_mk]
      rw [tilingTo_psi, tilingTo_psi]
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem sum_tilingRankCount_eq_card {B : Board} (hY : IsYoungBoard B) {M : ℕ}
    (hzero : ∀ k > M, tilingRankCount B k = 0) :
    ∑ k ∈ Finset.range (M + 1), tilingRankCount B k = tilingCount B := by
  by_cases hne : Nonempty (Tiling B)
  · rcases young_unique_minimal_and_graded hY hne with ⟨T₀, hmin, huniq, _, hpsi⟩
    have hbound : ∀ T : DominoFlips.Tiling B, T.psi ≤ (tilingTo T₀).psi + (M : ℤ) := by
      intro T
      by_contra hgt
      push Not at hgt
      set k : ℕ := (T.psi - (tilingTo T₀).psi).toNat
      have hkM : k > M := by omega
      have h0 : DominoFlips.tilingRankCount B k = 0 := by
        rw [← tilingRankCount_eq]; exact hzero k hkM
      rw [DominoFlips.tilingRankCount_eq_card_psi hY (isMinimalTiling_iff.mp hmin) k] at h0
      have hmem : T ∈ Finset.univ.filter (fun T' : DominoFlips.Tiling B => T'.psi = (tilingTo T₀).psi + (k : ℤ)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hpos : 0 < (Finset.univ.filter (fun T' : DominoFlips.Tiling B => T'.psi = (tilingTo T₀).psi + (k : ℤ))).card :=
        Finset.card_pos.mpr ⟨T, hmem⟩
      omega
    rw [tilingCount_eq, ← DominoFlips.sum_tilingRankCount_eq_card hY (isMinimalTiling_iff.mp hmin) hbound]
    exact Finset.sum_congr rfl fun k _ => tilingRankCount_eq B k
  · have hemp : IsEmpty (Tiling B) := not_nonempty_iff.mp hne
    have hcnt : tilingCount B = 0 := by
      rw [tilingCount_eq]
      have _ : IsEmpty (DominoFlips.Tiling B) := (tilingEquiv B).isEmpty_congr.mp hemp
      exact Fintype.card_eq_zero
    rw [hcnt]
    apply Finset.sum_eq_zero
    intro k _
    rw [tilingRankCount_eq]
    have _ : IsEmpty (DominoFlips.Tiling B) := (tilingEquiv B).isEmpty_congr.mp hemp
    unfold DominoFlips.tilingRankCount
    simp

/-! ### 3. Width-3 slice lattice `L_k`, bijection, and hexagon-chain poset `P_k` -/

theorem width3Vec_coordSum_bounds {k : ℕ} (v : Width3Vec k) :
    -((2 * k - 1 : ℕ) : ℤ) ≤ v.coordSum ∧ v.coordSum ≤ ((2 * k - 1 : ℕ) : ℤ) := by
  rw [← vecTo_coordSum]; exact DominoFlips.Width3Vec.coordSum_bounds (vecTo v)

theorem width3Vec_covBy_iff_unitStepUp {k : ℕ} (hk : 1 ≤ k) {v w : Width3Vec k} :
    Width3Vec.CovBy v w ↔ Width3Vec.UnitStepUp v w := by
  rw [vecCovBy_iff, unitStepUp_iff]
  exact DominoFlips.Width3Vec.covBy_iff_unitStepUp hk

theorem width3_bijection_and_grading {k : ℕ} (hk : 1 ≤ k) :
    ∃ f : Tiling (rectBoard 3 (2 * k)) → Width3Vec k,
      (∀ T p, (f T).val p =
        if p.val % 2 = 0 then oddPatToTri (crossPat T (p.val + 1))
        else evenPatToTri (crossPat T (p.val + 1))) ∧
      Function.Bijective f ∧
      (∀ T₁ T₂, UpFlip (rectBoard 3 (2 * k)) T₁ T₂ ↔ Width3Vec.UnitStepUp (f T₁) (f T₂)) ∧
      (∀ T₁ T₂, (∃ n : ℕ, UpFlipPath (rectBoard 3 (2 * k)) n T₁ T₂) ↔ Width3Vec.le (f T₁) (f T₂)) ∧
      (∃ T₀ : Tiling (rectBoard 3 (2 * k)),
        IsMinimalTiling (rectBoard 3 (2 * k)) T₀ ∧
        (∀ T, UpFlipPath (rectBoard 3 (2 * k)) (((2 * k - 1 : ℕ) : ℤ) + (f T).coordSum).toNat T₀ T ∧
          T.psi = (f T).coordSum ∧ T.totalHorizWeight = (k : ℤ) + (f T).coordSum)) := by
  let f : Tiling (rectBoard 3 (2 * k)) → Width3Vec k :=
    fun T => vecFrom (DominoFlips.tilingToVec (tilingTo T))
  have hvf : ∀ T, vecTo (f T) = DominoFlips.tilingToVec (tilingTo T) :=
    fun T => vecTo_from _
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro T p
    apply triTo_inj
    change (vecTo (f T)).val p = _
    rw [hvf, DominoFlips.tilingToVec]
    dsimp only
    split_ifs <;> rw [crossPat_eq]
    · exact (triTo_oddPatToTri _).symm
    · exact (triTo_evenPatToTri _).symm
  · exact ((vecEquiv k).symm.bijective.comp (DominoFlips.tilingEquivWidth3Vec k).bijective).comp
      (tilingEquiv _).bijective
  · intro T₁ T₂
    rw [upFlip_iff, unitStepUp_iff, hvf, hvf]
    exact DominoFlips.upFlip_iff_unitStepUp (tilingTo T₁) (tilingTo T₂)
  · intro T₁ T₂
    rw [vecLe_iff, hvf, hvf]
    simp only [upFlipPath_iff]
    exact DominoFlips.width3_reachable_iff_le hk (tilingTo T₁) (tilingTo T₂)
  · let T₀' : DominoFlips.Tiling (rectBoard 3 (2 * k)) := DominoFlips.vecToTiling (DominoFlips.Width3Vec.botVec k)
    refine ⟨tilingFrom T₀', ?_, ?_⟩
    · rw [isMinimalTiling_iff, tilingTo_from]
      exact (DominoFlips.width3_rank_and_weights hk (DominoFlips.vecToTiling (DominoFlips.Width3Vec.botVec k))).1
    · intro T
      have h := DominoFlips.width3_rank_and_weights hk (tilingTo T)
      rw [upFlipPath_iff, tilingTo_from, ← vecTo_coordSum, hvf, ← tilingTo_psi,
        ← tilingTo_totalHorizWeight]
      exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem tilingRankCount_width3_eq_card {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    tilingRankCount (rectBoard 3 (2 * k)) r =
      Nat.card {v : Width3Vec k // v.coordSum = (r : ℤ) - ((2 * k - 1 : ℕ) : ℤ)} := by
  classical
  rw [tilingRankCount_eq, rectBoard_eq, DominoFlips.tilingRankCount_width3_eq_card hk r]
  have heq : {v : Width3Vec k // v.coordSum = (r : ℤ) - ((2 * k - 1 : ℕ) : ℤ)} ≃
      {v : DominoFlips.Width3Vec k // v.coordSum = (r : ℤ) - ((2 * k - 1 : ℕ) : ℤ)} :=
    Equiv.subtypeEquiv (vecEquiv k) fun v => by
      dsimp only [vecEquiv, Equiv.coe_fn_mk]; rw [vecTo_coordSum]
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem tilingRankCount_width3_eq_zero_of_gt {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : 4 * k - 2 < r) :
    tilingRankCount (rectBoard 3 (2 * k)) r = 0 := by
  rw [tilingRankCount_eq]; exact DominoFlips.tilingRankCount_width3_eq_zero_of_gt hk hr

theorem tilingRankCount_width3_transpose {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : r ≤ 4 * k - 2) :
    tilingRankCount (rectBoard (2 * k) 3) r =
      tilingRankCount (rectBoard 3 (2 * k)) (4 * k - 2 - r) := by
  rw [tilingRankCount_eq, tilingRankCount_eq]
  exact DominoFlips.tilingRankCount_width3_transpose hk hr

theorem card_hexagonElem_of_pos {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (HexagonElem k) = 4 * k - 2 := by
  rw [Nat.card_congr (hexEquiv k), Nat.card_eq_fintype_card]
  exact DominoFlips.card_hexagonElem_of_pos hk

theorem hexagonElem_covBy_iff {k : ℕ} (hk : 1 ≤ k) (x y : HexagonElem k) :
    hexCovBy x y ↔
      (x.top = false ∧ y.top = true ∧ x.idx = y.idx ∧ x.idx.val % 2 = 0) ∨
      (x.top = false ∧ y.top = false ∧ x.idx.val % 2 = 1 ∧
        (y.idx.val + 1 = x.idx.val ∨ x.idx.val + 1 = y.idx.val)) ∨
      (x.top = true ∧ y.top = true ∧ y.idx.val % 2 = 1 ∧
        (x.idx.val + 1 = y.idx.val ∨ y.idx.val + 1 = x.idx.val)) := by
  rw [hexCovBy_iff]
  exact DominoFlips.hexagonElem_covBy_iff hk (hexTo x) (hexTo y)

theorem width3Vec_orderIso_hexIdeal (k : ℕ) :
    ∃ g : Width3Vec k → HexOrderIdeal k,
      Function.Bijective g ∧
      (∀ v x, x ∈ (g v).elems ↔ if x.top then v.val x.idx = .pos else v.val x.idx ≠ .neg) ∧
      (∀ v w, (g v).elems ⊆ (g w).elems ↔ Width3Vec.le v w) ∧
      (∀ v, ((g v).elems.card : ℤ) = ((2 * k - 1 : ℕ) : ℤ) + v.coordSum) := by
  let g : Width3Vec k → HexOrderIdeal k :=
    fun v => idealFrom (DominoFlips.vecToHexIdeal (vecTo v))
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · exact ((idealEquiv k).symm.bijective.comp (DominoFlips.width3VecOrderIsoHexIdeal k).bijective).comp
      (vecEquiv k).bijective
  · intro v x
    change x ∈ (DominoFlips.vecToHexIdeal (vecTo v)).elems.image hexFrom ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' := (Finset.mem_filter.mp hy).2
      dsimp only [vecTo] at hy'
      change if y.top then (v.val y.idx = .pos) else (v.val y.idx ≠ .neg)
      split_ifs at hy' ⊢
      · exact triTo_inj hy'
      · intro h; exact hy' (congrArg triTo h)
    · intro h
      refine ⟨hexTo x, ?_, hexFrom_to x⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases x with ⟨idx, top⟩
      dsimp only [vecTo, hexTo]
      cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      · intro h0; exact h (triTo_inj h0)
      · exact congrArg triTo h
  · intro v w
    change (DominoFlips.vecToHexIdeal (vecTo v)).elems.image hexFrom ⊆
      (DominoFlips.vecToHexIdeal (vecTo w)).elems.image hexFrom ↔ Width3Vec.le v w
    rw [Finset.image_subset_image_iff hexFrom_inj, vecLe_iff]
    exact (DominoFlips.width3VecOrderIsoHexIdeal k).map_rel_iff
  · intro v
    change (((DominoFlips.vecToHexIdeal (vecTo v)).elems.image hexFrom).card : ℤ) = _
    rw [Finset.card_image_of_injective _ hexFrom_inj, ← vecTo_coordSum]
    exact DominoFlips.card_vecToHexIdeal (vecTo v)

/-! ### 4. Generating function, transfer matrix `T`, recurrences, `A001835`, and obstruction -/

theorem cPoly_eq_uPoly : cPoly = uPoly * uPoly + uPoly - 2 := by
  rw [cPoly_eq, uPoly_eq, DominoFlips.cPoly_eq_uPoly]; ring

theorem blockPoly_zero : blockPoly 0 = 1 :=
  DominoFlips.blockPoly_zero

theorem blockPoly_one : blockPoly 1 = qPow (-1) + 1 + qPow 1 := by
  rw [blockPoly_eq, qPow_eq, DominoFlips.blockPoly_one]; ring

theorem blockPoly_two : blockPoly 2 = cPoly + 1 :=
  DominoFlips.blockPoly_two

theorem coeff_blockPoly (j : ℕ) (s : ℤ) :
    (blockPoly j).coeff s = if |s| ≤ (j : ℤ) then 1 else 0 :=
  DominoFlips.coeff_blockPoly j s

theorem isBlockNonneg_add {f g : LPoly} (hf : IsBlockNonneg f) (hg : IsBlockNonneg g) :
    IsBlockNonneg (f + g) :=
  DominoFlips.isBlockNonneg_add hf hg

theorem isBlockNonneg_mul {f g : LPoly} (hf : IsBlockNonneg f) (hg : IsBlockNonneg g) :
    IsBlockNonneg (f * g) :=
  DominoFlips.isBlockNonneg_mul hf hg

theorem symm_and_unimodal_of_blockDecomp {f : LPoly} {N : ℕ} {m : ℕ → ℕ}
    (h : f = ∑ j ∈ Finset.range N, (m j : LPoly) * blockPoly j) :
    IsSymmLP f ∧ (∀ s : ℤ, 0 ≤ f.coeff s) ∧
      (∀ a b : ℕ, a ≤ b → f.coeff (b : ℤ) ≤ f.coeff (a : ℤ)) :=
  DominoFlips.symm_and_unimodal_of_blockDecomp h

theorem tilingRankCount_width3_eq_S_coeff {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    (tilingRankCount (rectBoard 3 (2 * k)) r : ℤ) =
      (S k).coeff ((r : ℤ) - ((2 * k - 1 : ℕ) : ℤ)) := by
  rw [tilingRankCount_eq, S_eq]; exact DominoFlips.tilingRankCount_width3_eq_S_coeff hk r

theorem S_symm (k : ℕ) : IsSymmLP (S k) := by
  rw [S_eq]; exact DominoFlips.S_symm k

theorem S_eq_centered_rankPoly {k : ℕ} (hk : 1 ≤ k) :
    S k = qPow (-((2 * k - 1 : ℕ) : ℤ)) *
      ∑ i ∈ Finset.range (4 * k - 1),
        (tilingRankCount (rectBoard 3 (2 * k)) i : LPoly) * qPow (i : ℤ) := by
  rw [S_eq, DominoFlips.S_eq_centered_rankPoly hk, qPow_eq]
  congr 1; exact Finset.sum_congr rfl fun i _ => by rw [tilingRankCount_eq, rectBoard_eq]

theorem S_eq_Tmat_pow (k : ℕ) : S k = ∑ i : Fin 3, ((Tmat ^ k).mulVec ![1, 0, 0]) i := by
  rw [S_eq]; exact DominoFlips.S_eq_Tmat_pow k

theorem trace_Tmat : Matrix.trace Tmat = blockPoly 2 :=
  DominoFlips.trace_Tmat

theorem det_Tmat : Matrix.det Tmat = 1 :=
  DominoFlips.det_Tmat

theorem principalMinors_Tmat :
    (Tmat 0 0 * Tmat 1 1 - Tmat 0 1 * Tmat 1 0) +
    (Tmat 0 0 * Tmat 2 2 - Tmat 0 2 * Tmat 2 0) +
    (Tmat 1 1 * Tmat 2 2 - Tmat 1 2 * Tmat 2 1) = blockPoly 2 :=
  DominoFlips.principalMinors_Tmat

theorem charpoly_Tmat :
    Tmat.charpoly =
      (Polynomial.X - 1) * (Polynomial.X ^ 2 - Polynomial.C cPoly * Polynomial.X + 1) :=
  DominoFlips.charpoly_Tmat

theorem D_one : D 1 = uPoly := by
  rw [D_eq]; exact DominoFlips.D_one

theorem D_two : D 2 = uPoly * cPoly := by
  rw [D_eq]; exact DominoFlips.D_two

theorem D_recurrence {k : ℕ} (hk : 1 ≤ k) : D (k + 2) = cPoly * D (k + 1) - D k := by
  simp only [D_eq]; exact DominoFlips.D_recurrence hk

theorem D_eq_uPoly_mul_V (k : ℕ) : D (k + 1) = uPoly * V k := by
  rw [D_eq, V_eq]; exact DominoFlips.D_eq_uPoly_mul_V k

theorem D_symm (k : ℕ) : IsSymmLP (D k) := by
  rw [D_eq]; exact DominoFlips.D_symm k

theorem S_recurrence (k : ℕ) : S (k + 3) = blockPoly 2 * (S (k + 2) - S (k + 1)) + S k := by
  simp only [S_eq]; exact DominoFlips.S_recurrence k

theorem S_one : S 1 = blockPoly 1 := by
  rw [S_eq]; exact DominoFlips.S_one

theorem S_eq_sum_D (k : ℕ) : S k = ∑ i ∈ Finset.range (k + 1), D i := by
  rw [S_eq, DominoFlips.S_eq_sum_D k]
  exact Finset.sum_congr rfl fun i _ => (D_eq i).symm

theorem S_powerSeries_identity :
    (1 - PowerSeries.X) * (1 - PowerSeries.C cPoly * PowerSeries.X + PowerSeries.X ^ 2) *
      PowerSeries.mk S =
    (1 - PowerSeries.C (qPow 2) * PowerSeries.X) *
      (1 - PowerSeries.C (qPow (-2)) * PowerSeries.X) := by
  have hS : S = DominoFlips.S := funext S_eq
  rw [hS]; exact DominoFlips.S_powerSeries_identity

theorem evalOne_S_eq_card {k : ℕ} (hk : 1 ≤ k) :
    evalOne (S k) = (tilingCount (rectBoard 3 (2 * k)) : ℤ) := by
  rw [S_eq, tilingCount_eq]; exact DominoFlips.evalOne_S_eq_card hk

theorem card_tiling_width3_recurrence {k : ℕ} (hk : 1 ≤ k) :
    tilingCount (rectBoard 3 (2 * (k + 2))) + tilingCount (rectBoard 3 (2 * k)) =
      4 * tilingCount (rectBoard 3 (2 * (k + 1))) := by
  simp only [tilingCount_eq]; exact DominoFlips.card_tiling_width3_recurrence hk

theorem card_tiling_3x2 : tilingCount (rectBoard 3 2) = 3 := by
  rw [tilingCount_eq]; exact DominoFlips.card_tiling_3x2

theorem card_tiling_3x4 : tilingCount (rectBoard 3 4) = 11 := by
  rw [tilingCount_eq]; exact DominoFlips.card_tiling_3x4

theorem card_tiling_3x6 : tilingCount (rectBoard 3 6) = 41 := by
  rw [tilingCount_eq]; exact DominoFlips.card_tiling_3x6

theorem card_tiling_3x8 : tilingCount (rectBoard 3 8) = 153 := by
  rw [tilingCount_eq]; exact DominoFlips.card_tiling_3x8

theorem no_blockNonneg_3x3_matrix (M : Matrix (Fin 3) (Fin 3) LPoly)
    (hnonneg : ∀ i j, IsBlockNonneg (M i j))
    (htrace : Matrix.trace M = blockPoly 2)
    (hminors :
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) +
      (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
      (M 1 1 * M 2 2 - M 1 2 * M 2 1) = blockPoly 2) : False :=
  DominoFlips.no_blockNonneg_3x3_matrix M hnonneg htrace hminors

/-! ### 5. Admissible UM-words, involution, width-3 main theorems, and strict positivity -/

theorem D_eq_admissible_umwords {k : ℕ} (hk : 1 ≤ k) :
    D k = ∑ᶠ y : {y : UMWord k // y.Admissible}, qPow y.1.endHeight := by
  classical
  rw [D_eq, DominoFlips.D_eq_admissible_umwords hk]
  let heq : {y : UMWord k // y.Admissible} ≃ {y : DominoFlips.UMWord k // y.Admissible} :=
    Equiv.subtypeEquiv (stepWordEquiv (2 * k - 1)) fun y => by
      dsimp only [stepWordEquiv, Equiv.coe_fn_mk]; exact admissible_iff y
  let _ : Fintype {y : UMWord k // y.Admissible} := Fintype.ofEquiv _ heq.symm
  rw [finsum_eq_sum_of_fintype]
  have hsub : ∑ y ∈ (Finset.univ : Finset (DominoFlips.UMWord k)).filter DominoFlips.StepWord.Admissible,
        DominoFlips.qPow y.endHeight =
      ∑ y : {y : DominoFlips.UMWord k // y.Admissible}, DominoFlips.qPow y.1.endHeight :=
    Finset.sum_subtype ((Finset.univ : Finset (DominoFlips.UMWord k)).filter DominoFlips.StepWord.Admissible)
      (p := DominoFlips.StepWord.Admissible) (fun x => by simp) (fun y => DominoFlips.qPow y.endHeight)
  rw [hsub]
  symm
  exact Fintype.sum_equiv heq _ _ fun y => by
    change qPow y.1.endHeight = DominoFlips.qPow (stepWordTo y.1).endHeight
    rw [qPow_eq, stepWordTo_endHeight]

theorem prefixHeight_nonneg_of_eventFree {k' : ℕ} (y : StepWord (2 * k' + 3))
    (hadm : y.Admissible) (hef : y.EventFree) :
    ∀ r ≤ 2 * k' + 3, 0 ≤ y.prefixHeight r := by
  intro r hr
  rw [← stepWordTo_prefixHeight]
  exact DominoFlips.prefixHeight_nonneg_of_eventFree (stepWordTo y)
    ((admissible_iff y).mp hadm) ((eventFree_iff y).mp hef) r hr

theorem eventFree_iff_conditions {k' : ℕ} (y : StepWord (2 * k' + 3)) :
    (y.Admissible ∧ y.EventFree) ↔ y.SatisfiesCond14 := by
  rw [admissible_iff, eventFree_iff, satisfiesCond14_iff]
  exact DominoFlips.eventFree_iff_conditions (stepWordTo y)

theorem D_diff_eq_eventFree {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    (D k).coeff (j : ℤ) - (D k).coeff ((j + 1 : ℕ) : ℤ) = (eventFreeCount k j : ℤ) := by
  rw [D_eq, eventFreeCount_eq]; exact DominoFlips.D_diff_eq_eventFree hk j

theorem D_coeff_eq_zero_of_abs_ge {k : ℕ} (hk : 1 ≤ k) {s : ℤ} (hs : (2 * k : ℤ) ≤ |s|) :
    (D k).coeff s = 0 := by
  rw [D_eq]; exact DominoFlips.D_coeff_eq_zero_of_abs_ge hk hs

theorem D_block_decomp {k : ℕ} (hk : 2 ≤ k) :
    D k = ∑ j ∈ Finset.range (2 * k), (eventFreeCount k j : LPoly) * blockPoly j := by
  rw [D_eq, DominoFlips.D_block_decomp hk]
  exact Finset.sum_congr rfl fun j _ => by rw [eventFreeCount_eq, blockPoly_eq]

theorem width3_block_decomp {k : ℕ} (hk : 1 ≤ k) :
    S k = ∑ j ∈ Finset.range (2 * k), (width3BlockMult k j : LPoly) * blockPoly j := by
  rw [S_eq, DominoFlips.width3_block_decomp hk]
  exact Finset.sum_congr rfl fun j _ => by rw [width3BlockMult_eq, blockPoly_eq]

theorem width3_rank_symm_and_unimodal {k : ℕ} (hk : 1 ≤ k) :
    (∀ i ≤ 4 * k - 2,
      tilingRankCount (rectBoard 3 (2 * k)) i =
        tilingRankCount (rectBoard 3 (2 * k)) (4 * k - 2 - i)) ∧
    (∀ i j, i ≤ j → j ≤ 2 * k - 1 →
      tilingRankCount (rectBoard 3 (2 * k)) i ≤ tilingRankCount (rectBoard 3 (2 * k)) j) ∧
    (∀ i j, 2 * k - 1 ≤ i → i ≤ j → j ≤ 4 * k - 2 →
      tilingRankCount (rectBoard 3 (2 * k)) j ≤ tilingRankCount (rectBoard 3 (2 * k)) i) := by
  simp only [tilingRankCount_eq]; exact DominoFlips.width3_rank_symm_and_unimodal hk

theorem width3_rank_symmetric {k : ℕ} (hk : 1 ≤ k) :
    IsSymmetric (rankCountList (rectBoard 3 (2 * k)) (4 * k - 2)) := by
  rw [rankCountList_eq]; exact DominoFlips.width3_rank_symmetric hk

theorem width3_rank_unimodal {k : ℕ} (hk : 1 ≤ k) :
    IsUnimodal (rankCountList (rectBoard 3 (2 * k)) (4 * k - 2)) := by
  rw [rankCountList_eq]; exact DominoFlips.width3_rank_unimodal hk

theorem width3_conjecture_holds (n : ℕ) (hn : 1 ≤ n) (heven : Even (3 * n)) :
    ∃ M : ℕ, (∀ r > M, tilingRankCount (rectBoard 3 n) r = 0) ∧
      IsUnimodal (rankCountList (rectBoard 3 n) M) := by
  simp only [tilingRankCount_eq, rankCountList_eq]
  exact DominoFlips.width3_conjecture_holds n hn heven

theorem width3_transposed_rank_symmetric {k : ℕ} (hk : 1 ≤ k) :
    IsSymmetric (rankCountList (rectBoard (2 * k) 3) (4 * k - 2)) := by
  rw [rankCountList_eq]; exact DominoFlips.width3_transposed_rank_symmetric hk

theorem width3_transposed_rank_unimodal {k : ℕ} (hk : 1 ≤ k) :
    IsUnimodal (rankCountList (rectBoard (2 * k) 3) (4 * k - 2)) := by
  rw [rankCountList_eq]; exact DominoFlips.width3_transposed_rank_unimodal hk

theorem width3_transposed_conjecture_holds (m : ℕ) (hm : 1 ≤ m) (heven : Even (m * 3)) :
    ∃ M : ℕ,
      (∀ r > M, tilingRankCount (rectBoard m 3) r = 0) ∧
      IsSymmetric (rankCountList (rectBoard m 3) M) ∧
      IsUnimodal (rankCountList (rectBoard m 3) M) := by
  simp only [tilingRankCount_eq, rankCountList_eq]
  exact DominoFlips.width3_transposed_conjecture_holds m hm heven

theorem eventFreeCount_le_succ {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    eventFreeCount k j ≤ eventFreeCount (k + 1) (j + 2) := by
  simp only [eventFreeCount_eq]; exact DominoFlips.eventFreeCount_le_succ hk j

theorem eventFreeCount_pos {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) {j : ℕ} (hj : j < 2 * k) :
    0 < eventFreeCount k j := by
  rw [eventFreeCount_eq]; exact DominoFlips.eventFreeCount_pos hk hj

theorem D_strictly_decreasing {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) {j : ℕ} (hj : j < 2 * k) :
    (D k).coeff ((j + 1 : ℕ) : ℤ) < (D k).coeff (j : ℤ) := by
  rw [D_eq]; exact DominoFlips.D_strictly_decreasing hk hj

/-! ### 6. Forced palindromy and Rolle/Newton real-rootedness obstructions -/

theorem rectBoard_tileable_of_even {m n : ℕ} (heven : Even (m * n)) :
    Nonempty (Tiling (rectBoard m n)) :=
  ⟨tilingFrom (DominoFlips.rectBoard_tileable_of_even heven).some⟩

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
  rcases DominoFlips.rectBoard_unique_min_max_and_topRank ⟨tilingTo hne.some⟩ with
    ⟨T₀, Ttop, R, hmin, hmax, hR, hlo, hhi, hzero, h1⟩
  let T₀' : DominoFlips.Tiling (rectBoard m n) := T₀
  let Ttop' : DominoFlips.Tiling (rectBoard m n) := Ttop
  refine ⟨tilingFrom T₀', tilingFrom Ttop', R, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T
    rw [isMinimalTiling_iff]
    have hm : DominoFlips.IsMinimalTiling (rectBoard m n) (tilingTo T) ↔ tilingTo T = T₀' := hmin (tilingTo T)
    rw [hm]
    exact ⟨fun h => by rw [← tilingFrom_to T, h], fun h => by rw [h, tilingTo_from]⟩
  · intro T
    rw [isMaximalTiling_iff]
    have hm : DominoFlips.IsMaximalTiling (rectBoard m n) (tilingTo T) ↔ tilingTo T = Ttop' := hmax (tilingTo T)
    rw [hm]
    exact ⟨fun h => by rw [← tilingFrom_to T, h], fun h => by rw [h, tilingTo_from]⟩
  · rw [upFlipPath_iff, tilingTo_from, tilingTo_from]; exact hR
  · intro T
    rw [upFlipPath_iff, tilingTo_from, ← tilingTo_psi T, ← tilingTo_psi (tilingFrom T₀'), tilingTo_from]
    exact hlo (tilingTo T)
  · intro T
    rw [upFlipPath_iff, tilingTo_from, ← tilingTo_psi T, ← tilingTo_psi (tilingFrom Ttop'), tilingTo_from]
    exact hhi (tilingTo T)
  · intro k hk; rw [tilingRankCount_eq, rectBoard_eq]; exact hzero k hk
  · rw [tilingRankCount_eq, rectBoard_eq]; exact h1

theorem rectBoard_selfDual_and_palindromic {m n : ℕ} (heven : Even (m * n))
    (hcond : Odd m ∨ Odd n ∨ m = n) :
    (∃ σ : Tiling (rectBoard m n) ≃ Tiling (rectBoard m n),
      ∀ T₁ T₂, UpFlip (rectBoard m n) (σ T₂) (σ T₁) ↔ UpFlip (rectBoard m n) T₁ T₂) ∧
    (∃ R : ℕ,
      (∀ k > R, tilingRankCount (rectBoard m n) k = 0) ∧
      tilingRankCount (rectBoard m n) R = 1 ∧
      (∀ k ≤ R, tilingRankCount (rectBoard m n) k = tilingRankCount (rectBoard m n) (R - k)) ∧
      IsSymmetric (rankCountList (rectBoard m n) R)) := by
  rcases DominoFlips.rectBoard_selfDual_and_palindromic heven hcond with ⟨⟨σ, hσ⟩, hpal⟩
  let σ' : DominoFlips.Tiling (rectBoard m n) ≃ DominoFlips.Tiling (rectBoard m n) := σ
  refine ⟨⟨((tilingEquiv (rectBoard m n)).trans σ').trans (tilingEquiv (rectBoard m n)).symm, fun T₁ T₂ => ?_⟩, ?_⟩
  · rw [upFlip_iff, upFlip_iff]
    change DominoFlips.UpFlip (rectBoard m n) (tilingTo (tilingFrom (σ' (tilingTo T₂))))
      (tilingTo (tilingFrom (σ' (tilingTo T₁)))) ↔ _
    rw [tilingTo_from, tilingTo_from]
    exact hσ (tilingTo T₁) (tilingTo T₂)
  · simpa only [tilingRankCount_eq, rankCountList_eq, rectBoard_eq, isSymmetric_eq] using hpal

theorem splits_reverse_real {f : Polynomial ℝ} (hf : f.Splits) : f.reverse.Splits :=
  DominoFlips.splits_reverse_real hf

theorem splits_derivative_real {f : Polynomial ℝ} (hf : f.Splits) :
    f.derivative.Splits :=
  DominoFlips.splits_derivative_real hf

theorem quadratic_discriminant_nonneg_of_splits {Q : Polynomial ℝ}
    (hQ : Q.Splits) (hdeg : Q.natDegree = 2) :
    4 * Q.coeff 2 * Q.coeff 0 ≤ Q.coeff 1 * Q.coeff 1 :=
  DominoFlips.quadratic_discriminant_nonneg_of_splits hQ hdeg

theorem newton_ineq_of_splits_real {f : Polynomial ℝ} (hf : f.Splits)
    {i : ℕ} (hi : i + 2 ≤ f.natDegree) :
    ((i + 2 : ℝ) * ((f.natDegree - i : ℕ) : ℝ)) * (f.coeff i * f.coeff (i + 2)) ≤
      ((i + 1 : ℝ) * ((f.natDegree - i - 1 : ℕ) : ℝ)) * (f.coeff (i + 1) * f.coeff (i + 1)) :=
  DominoFlips.newton_ineq_of_splits_real hf hi

theorem logConcave_of_splits_real {f : Polynomial ℝ} (hf : f.Splits)
    (hnn : ∀ j, 0 ≤ f.coeff j) (i : ℕ) :
    f.coeff i * f.coeff (i + 2) ≤ f.coeff (i + 1) * f.coeff (i + 1) :=
  DominoFlips.logConcave_of_splits_real hf hnn i

theorem not_splits_of_not_isLogConcave {B : Board} {M : ℕ}
    (hfail : ¬ IsLogConcave (rankCountList B M)) :
    ¬ (rankPolyReal B M).Splits := by
  rw [rankPolyReal_eq]
  rw [rankCountList_eq] at hfail
  exact DominoFlips.not_splits_of_not_isLogConcave hfail

theorem rect_3x2_not_splits : ¬ (rankPolyReal (rectBoard 3 2) 2).Splits := by
  rw [rankPolyReal_eq]; exact DominoFlips.rect_3x2_not_splits

theorem rect_3x4_not_splits : ¬ (rankPolyReal (rectBoard 3 4) 6).Splits := by
  rw [rankPolyReal_eq]; exact DominoFlips.rect_3x4_not_splits

theorem rect_3x6_not_splits : ¬ (rankPolyReal (rectBoard 3 6) 10).Splits := by
  rw [rankPolyReal_eq]; exact DominoFlips.rect_3x6_not_splits

theorem rect_3x8_not_splits : ¬ (rankPolyReal (rectBoard 3 8) 14).Splits := by
  rw [rankPolyReal_eq]; exact DominoFlips.rect_3x8_not_splits

theorem width3_small_failures :
    (∀ k ∈ ({2, 3, 4} : Finset ℕ),
      ¬ IsLogConcave (rankCountList (rectBoard 3 (2 * k)) (4 * k - 2))) ∧
    (∀ k ∈ ({1, 2, 3, 4} : Finset ℕ),
      ¬ (rankPolyReal (rectBoard 3 (2 * k)) (4 * k - 2)).Splits) := by
  simp only [rankCountList_eq, rankPolyReal_eq]; exact DominoFlips.width3_small_failures

/-! ### 7. Worked examples and sharp 40-square staircase counterexample -/

theorem rect_2x3_card : tilingCount (rectBoard 2 3) = 3 := by
  rw [tilingCount_eq]; exact DominoFlips.rect_2x3_card

theorem rect_2x3_upFlipCount : upFlipCount (rectBoard 2 3) = 2 := by
  rw [upFlipCount_eq]; exact DominoFlips.rect_2x3_upFlipCount

theorem rect_2x3_rankCountList : rankCountList (rectBoard 2 3) 2 = [1, 1, 1] := by
  rw [rankCountList_eq]; exact DominoFlips.rect_2x3_rankCountList

theorem rect_2x3_unimodal : IsUnimodal (rankCountList (rectBoard 2 3) 2) := by
  rw [rankCountList_eq]; exact DominoFlips.rect_2x3_unimodal

theorem rect_3x2_upFlipCount : upFlipCount (rectBoard 3 2) = 2 := by
  rw [upFlipCount_eq]; exact DominoFlips.rect_3x2_upFlipCount

theorem rect_3x2_rankCountList : rankCountList (rectBoard 3 2) 2 = [1, 1, 1] := by
  rw [rankCountList_eq]; exact DominoFlips.rect_3x2_rankCountList

theorem rect_3x2_no_real_roots : ∀ x : ℝ, x ^ 2 + x + 1 ≠ 0 :=
  DominoFlips.rect_3x2_no_real_roots

theorem rect_3x4_upFlipCount : upFlipCount (rectBoard 3 4) = 14 := by
  rw [upFlipCount_eq]; exact DominoFlips.rect_3x4_upFlipCount

theorem rect_3x4_rankCountList :
    rankCountList (rectBoard 3 4) 6 = [1, 1, 2, 3, 2, 1, 1] := by
  rw [rankCountList_eq]; exact DominoFlips.rect_3x4_rankCountList

theorem rect_3x4_not_logConcave : ¬ IsLogConcave (rankCountList (rectBoard 3 4) 6) := by
  rw [rankCountList_eq]; exact DominoFlips.rect_3x4_not_logConcave

theorem rect_4x4_card : tilingCount (rectBoard 4 4) = 36 := by
  rw [tilingCount_eq]; exact DominoFlips.rect_4x4_card

theorem rect_4x4_upFlipCount : upFlipCount (rectBoard 4 4) = 70 := by
  rw [upFlipCount_eq]; exact DominoFlips.rect_4x4_upFlipCount

theorem rect_4x4_rankCountList :
    rankCountList (rectBoard 4 4) 10 = [1, 1, 2, 5, 6, 6, 6, 5, 2, 1, 1] := by
  rw [rankCountList_eq]; exact DominoFlips.rect_4x4_rankCountList

theorem rect_4x4_symmetric : IsSymmetric (rankCountList (rectBoard 4 4) 10) := by
  rw [rankCountList_eq]; exact DominoFlips.rect_4x4_symmetric

theorem rect_4x4_unimodal : IsUnimodal (rankCountList (rectBoard 4 4) 10) := by
  rw [rankCountList_eq]; exact DominoFlips.rect_4x4_unimodal

theorem rect_4x4_flat_top :
    tilingRankCount (rectBoard 4 4) 4 = 6 ∧
    tilingRankCount (rectBoard 4 4) 5 = 6 ∧
    tilingRankCount (rectBoard 4 4) 6 = 6 := by
  simp only [tilingRankCount_eq]; exact DominoFlips.rect_4x4_flat_top

theorem rect_3x6_upFlipCount : upFlipCount (rectBoard 3 6) = 78 := by
  rw [upFlipCount_eq]; exact DominoFlips.rect_3x6_upFlipCount

theorem rect_3x6_rankCountList :
    rankCountList (rectBoard 3 6) 10 = [1, 2, 3, 5, 6, 7, 6, 5, 3, 2, 1] := by
  rw [rankCountList_eq]; exact DominoFlips.rect_3x6_rankCountList

theorem rect_3x6_not_logConcave : ¬ IsLogConcave (rankCountList (rectBoard 3 6) 10) := by
  rw [rankCountList_eq]; exact DominoFlips.rect_3x6_not_logConcave

theorem S_3_block_stack :
    S 3 = blockPoly 5 + blockPoly 4 + blockPoly 3 + 2 * blockPoly 2 + blockPoly 1 + blockPoly 0 := by
  rw [S_eq]; exact DominoFlips.S_3_block_stack

theorem rect_3x8_rankCountList :
    rankCountList (rectBoard 3 8) 14 =
      [1, 3, 5, 9, 13, 16, 19, 21, 19, 16, 13, 9, 5, 3, 1] := by
  rw [rankCountList_eq]; exact DominoFlips.rect_3x8_rankCountList

theorem rect_3x8_not_logConcave : ¬ IsLogConcave (rankCountList (rectBoard 3 8) 14) := by
  rw [rankCountList_eq]; exact DominoFlips.rect_3x8_not_logConcave

theorem S_4_block_stack :
    S 4 = blockPoly 7 + 2 * blockPoly 6 + 2 * blockPoly 5 + 4 * blockPoly 4 +
      4 * blockPoly 3 + 3 * blockPoly 2 + 3 * blockPoly 1 + 2 * blockPoly 0 := by
  rw [S_eq]; exact DominoFlips.S_4_block_stack

theorem rect_4x6_card : tilingCount (rectBoard 4 6) = 281 := by
  rw [tilingCount_eq]; exact DominoFlips.rect_4x6_card

theorem rect_4x6_rankCountList :
    rankCountList (rectBoard 4 6) 18 =
      [1, 2, 3, 7, 11, 16, 24, 31, 35, 35, 34, 29, 20, 14, 10, 5, 2, 1, 1] := by
  rw [rankCountList_eq]; exact DominoFlips.rect_4x6_rankCountList

theorem rect_4x6_unimodal : IsUnimodal (rankCountList (rectBoard 4 6) 18) := by
  rw [rankCountList_eq]; exact DominoFlips.rect_4x6_unimodal

theorem rect_4x6_not_symmetric : ¬ IsSymmetric (rankCountList (rectBoard 4 6) 18) := by
  rw [rankCountList_eq]; exact DominoFlips.rect_4x6_not_symmetric

theorem staircase40_isYoungBoard : IsYoungBoard staircase40 :=
  DominoFlips.staircase40_isYoungBoard

theorem staircase40_card_cells : staircase40.card = 40 :=
  DominoFlips.staircase40_card_cells

theorem staircase40_card_tilings : tilingCount staircase40 = 580 := by
  rw [tilingCount_eq]; exact DominoFlips.staircase40_card_tilings

theorem staircase40_rankCountList :
    rankCountList staircase40 26 =
      [1, 1, 2, 5, 8, 11, 16, 23, 29, 34, 40, 47, 49, 48, 49, 47, 40, 34, 29, 23, 16, 11, 8, 5, 2, 1, 1] := by
  rw [rankCountList_eq]; exact DominoFlips.staircase40_rankCountList

theorem staircase40_dip :
    tilingRankCount staircase40 11 = 47 ∧
    tilingRankCount staircase40 12 = 49 ∧
    tilingRankCount staircase40 13 = 48 ∧
    tilingRankCount staircase40 14 = 49 ∧
    tilingRankCount staircase40 15 = 47 := by
  simp only [tilingRankCount_eq]; exact DominoFlips.staircase40_dip

theorem staircase40_not_unimodal : ¬ IsUnimodal (rankCountList staircase40 26) := by
  rw [rankCountList_eq]; exact DominoFlips.staircase40_not_unimodal

theorem exists_nonunimodal_youngBoard :
    ∃ (parts : List ℕ) (M : ℕ),
      IsYoungBoard (youngBoard parts) ∧
      Nonempty (Tiling (youngBoard parts)) ∧
      ¬ IsUnimodal (rankCountList (youngBoard parts) M) := by
  rcases DominoFlips.exists_nonunimodal_youngBoard with ⟨parts, M, hY, hne, hnu⟩
  exact ⟨parts, M, hY, ⟨tilingFrom hne.some⟩, by rw [rankCountList_eq]; exact hnu⟩

/-! ### 8. All 5 Headline Proved Main Results (version 2 bundles) -/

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
  refine ⟨fun k hk => ?_, ?_, width3_transposed_conjecture_holds, rectBoard_3_odd_isEmpty⟩
  · have hsu := width3_rank_symm_and_unimodal hk
    exact ⟨fun r hr => tilingRankCount_width3_eq_zero_of_gt hk hr,
      hsu.1, hsu.2.1, hsu.2.2,
      width3_rank_symmetric hk, width3_rank_unimodal hk,
      S_eq_centered_rankPoly hk, width3_block_decomp hk,
      width3_transposed_rank_symmetric hk, width3_transposed_rank_unimodal hk⟩
  · intro n hn heven
    have h := DominoFlips.paper_thm1_width3_main.2.1 n hn heven
    simpa only [tilingRankCount_eq, rankCountList_eq, rectBoard_eq, isSymmetric_eq, isUnimodal_eq] using h

theorem paper_prop2_slice_lattice :
    (∀ k : ℕ, 1 ≤ k →
      (∃ f : Tiling (rectBoard 3 (2 * k)) → Width3Vec k,
        (∀ T p, (f T).val p =
          if p.val % 2 = 0 then oddPatToTri (crossPat T (p.val + 1))
          else evenPatToTri (crossPat T (p.val + 1))) ∧
        Function.Bijective f ∧
        (∀ T₁ T₂, UpFlip (rectBoard 3 (2 * k)) T₁ T₂ ↔ Width3Vec.UnitStepUp (f T₁) (f T₂)) ∧
        (∀ T₁ T₂, (∃ n : ℕ, UpFlipPath (rectBoard 3 (2 * k)) n T₁ T₂) ↔ Width3Vec.le (f T₁) (f T₂)) ∧
        (∃ T₀ : Tiling (rectBoard 3 (2 * k)),
          IsMinimalTiling (rectBoard 3 (2 * k)) T₀ ∧
          ∀ T, UpFlipPath (rectBoard 3 (2 * k)) (((2 * k - 1 : ℕ) : ℤ) + (f T).coordSum).toNat T₀ T ∧
            T.psi = (f T).coordSum)) ∧
      (∀ v w : Width3Vec k, Width3Vec.CovBy v w ↔ Width3Vec.UnitStepUp v w) ∧
      (∀ r : ℕ, tilingRankCount (rectBoard 3 (2 * k)) r =
        Nat.card {v : Width3Vec k // v.coordSum = (r : ℤ) - ((2 * k - 1 : ℕ) : ℤ)})) ∧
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
        tilingCount (rectBoard 3 (2 * (k + 2))) + tilingCount (rectBoard 3 (2 * k)) =
          4 * tilingCount (rectBoard 3 (2 * (k + 1))))) ∧
    (∀ k : ℕ, 1 ≤ k →
      Nat.card (HexagonElem k) = 4 * k - 2 ∧
      (∃ g : Width3Vec k → HexOrderIdeal k,
        Function.Bijective g ∧
        (∀ v x, x ∈ (g v).elems ↔ if x.top then v.val x.idx = .pos else v.val x.idx ≠ .neg) ∧
        (∀ v w, (g v).elems ⊆ (g w).elems ↔ Width3Vec.le v w) ∧
        (∀ v, ((g v).elems.card : ℤ) = ((2 * k - 1 : ℕ) : ℤ) + v.coordSum)) ∧
      (∀ x y : HexagonElem k, hexCovBy x y ↔
        (x.top = false ∧ y.top = true ∧ x.idx = y.idx ∧ x.idx.val % 2 = 0) ∨
        (x.top = false ∧ y.top = false ∧ x.idx.val % 2 = 1 ∧
          (y.idx.val + 1 = x.idx.val ∨ x.idx.val + 1 = y.idx.val)) ∨
        (x.top = true ∧ y.top = true ∧ y.idx.val % 2 = 1 ∧
          (x.idx.val + 1 = y.idx.val ∨ y.idx.val + 1 = x.idx.val)))) := by
  refine ⟨fun k hk => ?_, ?_, fun k hk => ?_⟩
  · rcases width3_bijection_and_grading hk with ⟨f, hform, hbij, hup, hreach, T₀, hmin, hgr⟩
    exact ⟨⟨f, hform, hbij, hup, hreach, T₀, hmin, fun T => ⟨(hgr T).1, (hgr T).2.1⟩⟩,
      fun _ _ => width3Vec_covBy_iff_unitStepUp hk,
      fun r => tilingRankCount_width3_eq_card hk r⟩
  · exact ⟨rfl, fun _ => rfl, S_powerSeries_identity, D_eq_uPoly_mul_V, S_recurrence,
      D_one, D_two, fun _ hk => D_recurrence hk, S_eq_Tmat_pow, charpoly_Tmat,
      fun _ hk => card_tiling_width3_recurrence hk⟩
  · exact ⟨card_hexagonElem_of_pos hk, width3Vec_orderIso_hexIdeal k,
      fun x y => hexagonElem_covBy_iff hk x y⟩

theorem paper_lem3_um_involution :
    (∀ k : ℕ, 1 ≤ k →
      D k = ∑ᶠ y : {y : UMWord k // y.Admissible}, qPow y.1.endHeight) ∧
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

theorem paper_prop5_worked_and_staircase :
    (∀ B : Board, IsYoungBoard B → Nonempty (Tiling B) →
      ∃ T₀ : Tiling B,
        IsMinimalTiling B T₀ ∧
        (∀ T : Tiling B, IsMinimalTiling B T ↔ T = T₀) ∧
        (∀ T : Tiling B, ∃! n : ℕ, UpFlipPath B n T₀ T) ∧
        (∀ T : Tiling B, UpFlipPath B (T.psi - T₀.psi).toNat T₀ T ∧ T₀.psi ≤ T.psi) ∧
        (∀ k : ℕ, tilingRankCount B k =
          Nat.card {T : Tiling B // T.psi = T₀.psi + (k : ℤ)})) ∧
    (tilingCount (rectBoard 2 3) = 3 ∧
      upFlipCount (rectBoard 2 3) = 2 ∧
      rankCountList (rectBoard 2 3) 2 = [1, 1, 1] ∧
      IsUnimodal (rankCountList (rectBoard 2 3) 2) ∧
      tilingCount (rectBoard 3 2) = 3 ∧
      upFlipCount (rectBoard 3 2) = 2 ∧
      rankCountList (rectBoard 3 2) 2 = [1, 1, 1] ∧
      tilingCount (rectBoard 3 4) = 11 ∧
      upFlipCount (rectBoard 3 4) = 14 ∧
      rankCountList (rectBoard 3 4) 6 = [1, 1, 2, 3, 2, 1, 1] ∧
      tilingCount (rectBoard 4 4) = 36 ∧
      upFlipCount (rectBoard 4 4) = 70 ∧
      rankCountList (rectBoard 4 4) 10 = [1, 1, 2, 5, 6, 6, 6, 5, 2, 1, 1] ∧
      IsSymmetric (rankCountList (rectBoard 4 4) 10) ∧
      IsUnimodal (rankCountList (rectBoard 4 4) 10) ∧
      (tilingRankCount (rectBoard 4 4) 4 = 6 ∧
        tilingRankCount (rectBoard 4 4) 5 = 6 ∧
        tilingRankCount (rectBoard 4 4) 6 = 6) ∧
      tilingCount (rectBoard 3 6) = 41 ∧
      upFlipCount (rectBoard 3 6) = 78 ∧
      rankCountList (rectBoard 3 6) 10 = [1, 2, 3, 5, 6, 7, 6, 5, 3, 2, 1] ∧
      S 3 = blockPoly 5 + blockPoly 4 + blockPoly 3 + 2 * blockPoly 2 + blockPoly 1 + blockPoly 0 ∧
      tilingCount (rectBoard 3 8) = 153 ∧
      rankCountList (rectBoard 3 8) 14 =
        [1, 3, 5, 9, 13, 16, 19, 21, 19, 16, 13, 9, 5, 3, 1] ∧
      S 4 = blockPoly 7 + 2 * blockPoly 6 + 2 * blockPoly 5 + 4 * blockPoly 4 +
        4 * blockPoly 3 + 3 * blockPoly 2 + 3 * blockPoly 1 + 2 * blockPoly 0 ∧
      tilingCount (rectBoard 4 6) = 281 ∧
      rankCountList (rectBoard 4 6) 18 =
        [1, 2, 3, 7, 11, 16, 24, 31, 35, 35, 34, 29, 20, 14, 10, 5, 2, 1, 1] ∧
      IsUnimodal (rankCountList (rectBoard 4 6) 18) ∧
      ¬ IsSymmetric (rankCountList (rectBoard 4 6) 18)) ∧
    (IsYoungBoard staircase40 ∧
      staircase40.card = 40 ∧
      tilingCount staircase40 = 580 ∧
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

end DominoFlipsChallenge
