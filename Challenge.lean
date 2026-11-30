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

/-!
# Palomar Challenge: Domino Flips on a Rectangle (137 Compared Theorems)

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

/-! ### 1. Sanity witnesses, board, domino, flip, and sequence lemmas (22 theorems) -/

theorem sanity_isBlue_origin : isBlue 0 0 = true := by sorry

theorem sanity_isBlue_0_1 : isBlue 0 1 = false := by sorry

theorem sanity_vertWeight_0_1 : (Domino.vert 0 1).vertWeight = 1 := by sorry

theorem sanity_rect_3x4_rank3 : tilingRankCount (rectBoard 3 4) 3 = 3 := by sorry

theorem sanity_staircase40_rank13 : tilingRankCount staircase40 13 = 48 := by sorry

theorem isBlue_iff (r c : ℕ) : isBlue r c = true ↔ (r + c) % 2 = 0 := by sorry

theorem isBlue_swap (r c : ℕ) : isBlue c r = isBlue r c := by sorry

theorem mem_rectBoard {m n r c : ℕ} : (r, c) ∈ rectBoard m n ↔ r < m ∧ c < n := by sorry

theorem card_rectBoard (m n : ℕ) : (rectBoard m n).card = m * n := by sorry

theorem isYoungBoard_rectBoard (m n : ℕ) : IsYoungBoard (rectBoard m n) := by sorry

theorem domino_card_cells (d : Domino) : d.cells.card = 2 := by sorry

theorem domino_cells_injective : Function.Injective Domino.cells := by sorry

theorem domino_transpose_transpose (d : Domino) : d.transpose.transpose = d := by sorry

theorem tiling_card_doms_mul_two {B : Board} (T : Tiling B) : 2 * T.doms.card = B.card := by sorry

theorem rectBoard_odd_isEmpty {m n : ℕ} (hodd : Odd (m * n)) :
    IsEmpty (Tiling (rectBoard m n)) := by sorry

theorem rectBoard_3_odd_isEmpty (k : ℕ) :
    IsEmpty (Tiling (rectBoard 3 (2 * k + 1))) := by sorry

theorem upFlip_psi {B : Board} {T₁ T₂ : Tiling B} (h : UpFlip B T₁ T₂) :
    T₂.psi = T₁.psi + 1 := by sorry

theorem upFlip_totalHorizWeight {B : Board} {T₁ T₂ : Tiling B} (h : UpFlip B T₁ T₂) :
    T₂.totalHorizWeight = T₁.totalHorizWeight + 1 := by sorry

theorem upFlipPath_psi {B : Board} {n : ℕ} {T₁ T₂ : Tiling B} (h : UpFlipPath B n T₁ T₂) :
    T₂.psi = T₁.psi + (n : ℤ) := by sorry

theorem upFlipPath_length_unique {B : Board} {m n : ℕ} {T₁ T₂ : Tiling B}
    (h1 : UpFlipPath B m T₁ T₂) (h2 : UpFlipPath B n T₁ T₂) : m = n := by sorry

theorem upFlipPath_acyclic {B : Board} {n : ℕ} {T : Tiling B} (h : UpFlipPath B n T T) :
    n = 0 := by sorry

theorem isUnimodal_iff_no_dip (l : List ℕ) :
    IsUnimodal l ↔
      ¬ ∃ (i j k : ℕ) (hk : k < l.length) (hij : i < j) (hjk : j < k),
        l[j]'(lt_trans hjk hk) < l[i]'(lt_trans hij (lt_trans hjk hk)) ∧
        l[j]'(lt_trans hjk hk) < l[k] := by sorry

theorem isUnimodal_reverse {l : List ℕ} (h : IsUnimodal l) : IsUnimodal l.reverse := by sorry

/-! ### 2. Universal Thurston grading on Young diagrams (3 theorems) -/

theorem young_unique_minimal_and_graded {B : Board} (hY : IsYoungBoard B)
    (hne : Nonempty (Tiling B)) :
    ∃ T₀ : Tiling B,
      IsMinimalTiling B T₀ ∧
      (∀ T : Tiling B, IsMinimalTiling B T ↔ T = T₀) ∧
      (∀ T : Tiling B, ∃! n : ℕ, UpFlipPath B n T₀ T) ∧
      (∀ T : Tiling B, UpFlipPath B (T.psi - T₀.psi).toNat T₀ T ∧ T₀.psi ≤ T.psi) := by sorry

theorem tilingRankCount_eq_card_psi {B : Board} (hY : IsYoungBoard B) {T₀ : Tiling B}
    (hT₀ : IsMinimalTiling B T₀) (k : ℕ) :
    tilingRankCount B k = Nat.card {T : Tiling B // T.psi = T₀.psi + (k : ℤ)} := by sorry

theorem sum_tilingRankCount_eq_card {B : Board} (hY : IsYoungBoard B) {M : ℕ}
    (hzero : ∀ k > M, tilingRankCount B k = 0) :
    ∑ k ∈ Finset.range (M + 1), tilingRankCount B k = tilingCount B := by sorry

/-! ### 3. Width-3 slice lattice `L_k`, bijection, and hexagon-chain poset `P_k` (9 theorems) -/

theorem width3Vec_coordSum_bounds {k : ℕ} (v : Width3Vec k) :
    -((2 * k - 1 : ℕ) : ℤ) ≤ v.coordSum ∧ v.coordSum ≤ ((2 * k - 1 : ℕ) : ℤ) := by sorry

theorem width3Vec_covBy_iff_unitStepUp {k : ℕ} (hk : 1 ≤ k) {v w : Width3Vec k} :
    Width3Vec.CovBy v w ↔ Width3Vec.UnitStepUp v w := by sorry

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
          T.psi = (f T).coordSum ∧ T.totalHorizWeight = (k : ℤ) + (f T).coordSum)) := by sorry

theorem tilingRankCount_width3_eq_card {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    tilingRankCount (rectBoard 3 (2 * k)) r =
      Nat.card {v : Width3Vec k // v.coordSum = (r : ℤ) - ((2 * k - 1 : ℕ) : ℤ)} := by sorry

theorem tilingRankCount_width3_eq_zero_of_gt {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : 4 * k - 2 < r) :
    tilingRankCount (rectBoard 3 (2 * k)) r = 0 := by sorry

theorem tilingRankCount_width3_transpose {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : r ≤ 4 * k - 2) :
    tilingRankCount (rectBoard (2 * k) 3) r =
      tilingRankCount (rectBoard 3 (2 * k)) (4 * k - 2 - r) := by sorry

theorem card_hexagonElem_of_pos {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (HexagonElem k) = 4 * k - 2 := by sorry

theorem hexagonElem_covBy_iff {k : ℕ} (hk : 1 ≤ k) (x y : HexagonElem k) :
    hexCovBy x y ↔
      (x.top = false ∧ y.top = true ∧ x.idx = y.idx ∧ x.idx.val % 2 = 0) ∨
      (x.top = false ∧ y.top = false ∧ x.idx.val % 2 = 1 ∧
        (y.idx.val + 1 = x.idx.val ∨ x.idx.val + 1 = y.idx.val)) ∨
      (x.top = true ∧ y.top = true ∧ y.idx.val % 2 = 1 ∧
        (x.idx.val + 1 = y.idx.val ∨ y.idx.val + 1 = x.idx.val)) := by sorry

theorem width3Vec_orderIso_hexIdeal (k : ℕ) :
    ∃ g : Width3Vec k → HexOrderIdeal k,
      Function.Bijective g ∧
      (∀ v x, x ∈ (g v).elems ↔ if x.top then v.val x.idx = .pos else v.val x.idx ≠ .neg) ∧
      (∀ v w, (g v).elems ⊆ (g w).elems ↔ Width3Vec.le v w) ∧
      (∀ v, ((g v).elems.card : ℤ) = ((2 * k - 1 : ℕ) : ℤ) + v.coordSum) := by sorry

/-! ### 4. Generating function, transfer matrix `T`, recurrences, `A001835`, and obstruction (27 theorems) -/

theorem cPoly_eq_uPoly : cPoly = uPoly * uPoly + uPoly - 2 := by sorry

theorem blockPoly_zero : blockPoly 0 = 1 := by sorry

theorem blockPoly_one : blockPoly 1 = qPow (-1) + 1 + qPow 1 := by sorry

theorem blockPoly_two : blockPoly 2 = cPoly + 1 := by sorry

theorem coeff_blockPoly (j : ℕ) (s : ℤ) :
    (blockPoly j).coeff s = if |s| ≤ (j : ℤ) then 1 else 0 := by sorry

theorem isBlockNonneg_add {f g : LPoly} (hf : IsBlockNonneg f) (hg : IsBlockNonneg g) :
    IsBlockNonneg (f + g) := by sorry

theorem isBlockNonneg_mul {f g : LPoly} (hf : IsBlockNonneg f) (hg : IsBlockNonneg g) :
    IsBlockNonneg (f * g) := by sorry

theorem symm_and_unimodal_of_blockDecomp {f : LPoly} {N : ℕ} {m : ℕ → ℕ}
    (h : f = ∑ j ∈ Finset.range N, (m j : LPoly) * blockPoly j) :
    IsSymmLP f ∧ (∀ s : ℤ, 0 ≤ f.coeff s) ∧
      (∀ a b : ℕ, a ≤ b → f.coeff (b : ℤ) ≤ f.coeff (a : ℤ)) := by sorry

theorem tilingRankCount_width3_eq_S_coeff {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    (tilingRankCount (rectBoard 3 (2 * k)) r : ℤ) =
      (S k).coeff ((r : ℤ) - ((2 * k - 1 : ℕ) : ℤ)) := by sorry

theorem S_symm (k : ℕ) : IsSymmLP (S k) := by sorry

theorem S_eq_centered_rankPoly {k : ℕ} (hk : 1 ≤ k) :
    S k = qPow (-((2 * k - 1 : ℕ) : ℤ)) *
      ∑ i ∈ Finset.range (4 * k - 1),
        (tilingRankCount (rectBoard 3 (2 * k)) i : LPoly) * qPow (i : ℤ) := by sorry

theorem S_eq_Tmat_pow (k : ℕ) : S k = ∑ i : Fin 3, ((Tmat ^ k).mulVec ![1, 0, 0]) i := by sorry

theorem trace_Tmat : Matrix.trace Tmat = blockPoly 2 := by sorry

theorem det_Tmat : Matrix.det Tmat = 1 := by sorry

theorem principalMinors_Tmat :
    (Tmat 0 0 * Tmat 1 1 - Tmat 0 1 * Tmat 1 0) +
    (Tmat 0 0 * Tmat 2 2 - Tmat 0 2 * Tmat 2 0) +
    (Tmat 1 1 * Tmat 2 2 - Tmat 1 2 * Tmat 2 1) = blockPoly 2 := by sorry

theorem charpoly_Tmat :
    Tmat.charpoly =
      (Polynomial.X - 1) * (Polynomial.X ^ 2 - Polynomial.C cPoly * Polynomial.X + 1) := by sorry

theorem D_one : D 1 = uPoly := by sorry

theorem D_two : D 2 = uPoly * cPoly := by sorry

theorem D_recurrence {k : ℕ} (hk : 1 ≤ k) : D (k + 2) = cPoly * D (k + 1) - D k := by sorry

theorem D_eq_uPoly_mul_V (k : ℕ) : D (k + 1) = uPoly * V k := by sorry

theorem D_symm (k : ℕ) : IsSymmLP (D k) := by sorry

theorem S_recurrence (k : ℕ) : S (k + 3) = blockPoly 2 * (S (k + 2) - S (k + 1)) + S k := by sorry

theorem S_one : S 1 = blockPoly 1 := by sorry

theorem S_eq_sum_D (k : ℕ) : S k = ∑ i ∈ Finset.range (k + 1), D i := by sorry

theorem S_powerSeries_identity :
    (1 - PowerSeries.X) * (1 - PowerSeries.C cPoly * PowerSeries.X + PowerSeries.X ^ 2) *
      PowerSeries.mk S =
    (1 - PowerSeries.C (qPow 2) * PowerSeries.X) *
      (1 - PowerSeries.C (qPow (-2)) * PowerSeries.X) := by sorry

theorem evalOne_S_eq_card {k : ℕ} (hk : 1 ≤ k) :
    evalOne (S k) = (tilingCount (rectBoard 3 (2 * k)) : ℤ) := by sorry

theorem card_tiling_width3_recurrence {k : ℕ} (hk : 1 ≤ k) :
    tilingCount (rectBoard 3 (2 * (k + 2))) + tilingCount (rectBoard 3 (2 * k)) =
      4 * tilingCount (rectBoard 3 (2 * (k + 1))) := by sorry

theorem card_tiling_3x2 : tilingCount (rectBoard 3 2) = 3 := by sorry

theorem card_tiling_3x4 : tilingCount (rectBoard 3 4) = 11 := by sorry

theorem card_tiling_3x6 : tilingCount (rectBoard 3 6) = 41 := by sorry

theorem card_tiling_3x8 : tilingCount (rectBoard 3 8) = 153 := by sorry

theorem no_blockNonneg_3x3_matrix (M : Matrix (Fin 3) (Fin 3) LPoly)
    (hnonneg : ∀ i j, IsBlockNonneg (M i j))
    (htrace : Matrix.trace M = blockPoly 2)
    (hminors :
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) +
      (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
      (M 1 1 * M 2 2 - M 1 2 * M 2 1) = blockPoly 2) : False := by sorry

/-! ### 5. Admissible UM-words, involution, width-3 main theorems, and strict positivity (16 theorems) -/

theorem D_eq_admissible_umwords {k : ℕ} (hk : 1 ≤ k) :
    D k = ∑ᶠ y : {y : UMWord k // y.Admissible}, qPow y.1.endHeight := by sorry

theorem prefixHeight_nonneg_of_eventFree {k' : ℕ} (y : StepWord (2 * k' + 3))
    (hadm : y.Admissible) (hef : y.EventFree) :
    ∀ r ≤ 2 * k' + 3, 0 ≤ y.prefixHeight r := by sorry

theorem eventFree_iff_conditions {k' : ℕ} (y : StepWord (2 * k' + 3)) :
    (y.Admissible ∧ y.EventFree) ↔ y.SatisfiesCond14 := by sorry

theorem D_diff_eq_eventFree {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    (D k).coeff (j : ℤ) - (D k).coeff ((j + 1 : ℕ) : ℤ) = (eventFreeCount k j : ℤ) := by sorry

theorem D_coeff_eq_zero_of_abs_ge {k : ℕ} (hk : 1 ≤ k) {s : ℤ} (hs : (2 * k : ℤ) ≤ |s|) :
    (D k).coeff s = 0 := by sorry

theorem D_block_decomp {k : ℕ} (hk : 2 ≤ k) :
    D k = ∑ j ∈ Finset.range (2 * k), (eventFreeCount k j : LPoly) * blockPoly j := by sorry

theorem width3_block_decomp {k : ℕ} (hk : 1 ≤ k) :
    S k = ∑ j ∈ Finset.range (2 * k), (width3BlockMult k j : LPoly) * blockPoly j := by sorry

theorem width3_rank_symm_and_unimodal {k : ℕ} (hk : 1 ≤ k) :
    (∀ i ≤ 4 * k - 2,
      tilingRankCount (rectBoard 3 (2 * k)) i =
        tilingRankCount (rectBoard 3 (2 * k)) (4 * k - 2 - i)) ∧
    (∀ i j, i ≤ j → j ≤ 2 * k - 1 →
      tilingRankCount (rectBoard 3 (2 * k)) i ≤ tilingRankCount (rectBoard 3 (2 * k)) j) ∧
    (∀ i j, 2 * k - 1 ≤ i → i ≤ j → j ≤ 4 * k - 2 →
      tilingRankCount (rectBoard 3 (2 * k)) j ≤ tilingRankCount (rectBoard 3 (2 * k)) i) := by sorry

theorem width3_rank_symmetric {k : ℕ} (hk : 1 ≤ k) :
    IsSymmetric (rankCountList (rectBoard 3 (2 * k)) (4 * k - 2)) := by sorry

theorem width3_rank_unimodal {k : ℕ} (hk : 1 ≤ k) :
    IsUnimodal (rankCountList (rectBoard 3 (2 * k)) (4 * k - 2)) := by sorry

theorem width3_conjecture_holds (n : ℕ) (hn : 1 ≤ n) (heven : Even (3 * n)) :
    ∃ M : ℕ, (∀ r > M, tilingRankCount (rectBoard 3 n) r = 0) ∧
      IsUnimodal (rankCountList (rectBoard 3 n) M) := by sorry

theorem width3_transposed_rank_symmetric {k : ℕ} (hk : 1 ≤ k) :
    IsSymmetric (rankCountList (rectBoard (2 * k) 3) (4 * k - 2)) := by sorry

theorem width3_transposed_rank_unimodal {k : ℕ} (hk : 1 ≤ k) :
    IsUnimodal (rankCountList (rectBoard (2 * k) 3) (4 * k - 2)) := by sorry

theorem width3_transposed_conjecture_holds (m : ℕ) (hm : 1 ≤ m) (heven : Even (m * 3)) :
    ∃ M : ℕ,
      (∀ r > M, tilingRankCount (rectBoard m 3) r = 0) ∧
      IsSymmetric (rankCountList (rectBoard m 3) M) ∧
      IsUnimodal (rankCountList (rectBoard m 3) M) := by sorry

theorem eventFreeCount_le_succ {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    eventFreeCount k j ≤ eventFreeCount (k + 1) (j + 2) := by sorry

theorem eventFreeCount_pos {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) {j : ℕ} (hj : j < 2 * k) :
    0 < eventFreeCount k j := by sorry

theorem D_strictly_decreasing {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) {j : ℕ} (hj : j < 2 * k) :
    (D k).coeff ((j + 1 : ℕ) : ℤ) < (D k).coeff (j : ℤ) := by sorry

/-! ### 6. Forced palindromy and Rolle/Newton real-rootedness obstructions (14 theorems) -/

theorem rectBoard_tileable_of_even {m n : ℕ} (heven : Even (m * n)) :
    Nonempty (Tiling (rectBoard m n)) := by sorry

theorem rectBoard_unique_min_max_and_topRank {m n : ℕ}
    (hne : Nonempty (Tiling (rectBoard m n))) :
    ∃ (T₀ Ttop : Tiling (rectBoard m n)) (R : ℕ),
      (∀ T, IsMinimalTiling (rectBoard m n) T ↔ T = T₀) ∧
      (∀ T, IsMaximalTiling (rectBoard m n) T ↔ T = Ttop) ∧
      UpFlipPath (rectBoard m n) R T₀ Ttop ∧
      (∀ T, UpFlipPath (rectBoard m n) (T.psi - T₀.psi).toNat T₀ T ∧ T₀.psi ≤ T.psi) ∧
      (∀ T, UpFlipPath (rectBoard m n) (Ttop.psi - T.psi).toNat T Ttop ∧ T.psi ≤ Ttop.psi) ∧
      (∀ k > R, tilingRankCount (rectBoard m n) k = 0) ∧
      tilingRankCount (rectBoard m n) R = 1 := by sorry

theorem rectBoard_selfDual_and_palindromic {m n : ℕ} (heven : Even (m * n))
    (hcond : Odd m ∨ Odd n ∨ m = n) :
    (∃ σ : Tiling (rectBoard m n) ≃ Tiling (rectBoard m n),
      ∀ T₁ T₂, UpFlip (rectBoard m n) (σ T₂) (σ T₁) ↔ UpFlip (rectBoard m n) T₁ T₂) ∧
    (∃ R : ℕ,
      (∀ k > R, tilingRankCount (rectBoard m n) k = 0) ∧
      tilingRankCount (rectBoard m n) R = 1 ∧
      (∀ k ≤ R, tilingRankCount (rectBoard m n) k = tilingRankCount (rectBoard m n) (R - k)) ∧
      IsSymmetric (rankCountList (rectBoard m n) R)) := by sorry

theorem splits_reverse_real {f : Polynomial ℝ} (hf : f.Splits) : f.reverse.Splits := by sorry

theorem splits_derivative_real {f : Polynomial ℝ} (hf : f.Splits) :
    f.derivative.Splits := by sorry

theorem quadratic_discriminant_nonneg_of_splits {Q : Polynomial ℝ}
    (hQ : Q.Splits) (hdeg : Q.natDegree = 2) :
    4 * Q.coeff 2 * Q.coeff 0 ≤ Q.coeff 1 * Q.coeff 1 := by sorry

theorem newton_ineq_of_splits_real {f : Polynomial ℝ} (hf : f.Splits)
    {i : ℕ} (hi : i + 2 ≤ f.natDegree) :
    ((i + 2 : ℝ) * ((f.natDegree - i : ℕ) : ℝ)) * (f.coeff i * f.coeff (i + 2)) ≤
      ((i + 1 : ℝ) * ((f.natDegree - i - 1 : ℕ) : ℝ)) * (f.coeff (i + 1) * f.coeff (i + 1)) := by sorry

theorem logConcave_of_splits_real {f : Polynomial ℝ} (hf : f.Splits)
    (hnn : ∀ j, 0 ≤ f.coeff j) (i : ℕ) :
    f.coeff i * f.coeff (i + 2) ≤ f.coeff (i + 1) * f.coeff (i + 1) := by sorry

theorem not_splits_of_not_isLogConcave {B : Board} {M : ℕ}
    (hfail : ¬ IsLogConcave (rankCountList B M)) :
    ¬ (rankPolyReal B M).Splits := by sorry

theorem rect_3x2_not_splits : ¬ (rankPolyReal (rectBoard 3 2) 2).Splits := by sorry

theorem rect_3x4_not_splits : ¬ (rankPolyReal (rectBoard 3 4) 6).Splits := by sorry

theorem rect_3x6_not_splits : ¬ (rankPolyReal (rectBoard 3 6) 10).Splits := by sorry

theorem rect_3x8_not_splits : ¬ (rankPolyReal (rectBoard 3 8) 14).Splits := by sorry

theorem width3_small_failures :
    (∀ k ∈ ({2, 3, 4} : Finset ℕ),
      ¬ IsLogConcave (rankCountList (rectBoard 3 (2 * k)) (4 * k - 2))) ∧
    (∀ k ∈ ({1, 2, 3, 4} : Finset ℕ),
      ¬ (rankPolyReal (rectBoard 3 (2 * k)) (4 * k - 2)).Splits) := by sorry

/-! ### 7. Worked examples and sharp 40-square staircase counterexample (34 theorems) -/

theorem rect_2x3_card : tilingCount (rectBoard 2 3) = 3 := by sorry

theorem rect_2x3_upFlipCount : upFlipCount (rectBoard 2 3) = 2 := by sorry

theorem rect_2x3_rankCountList : rankCountList (rectBoard 2 3) 2 = [1, 1, 1] := by sorry

theorem rect_2x3_unimodal : IsUnimodal (rankCountList (rectBoard 2 3) 2) := by sorry

theorem rect_3x2_upFlipCount : upFlipCount (rectBoard 3 2) = 2 := by sorry

theorem rect_3x2_rankCountList : rankCountList (rectBoard 3 2) 2 = [1, 1, 1] := by sorry

theorem rect_3x2_no_real_roots : ∀ x : ℝ, x ^ 2 + x + 1 ≠ 0 := by sorry

theorem rect_3x4_upFlipCount : upFlipCount (rectBoard 3 4) = 14 := by sorry

theorem rect_3x4_rankCountList :
    rankCountList (rectBoard 3 4) 6 = [1, 1, 2, 3, 2, 1, 1] := by sorry

theorem rect_3x4_not_logConcave : ¬ IsLogConcave (rankCountList (rectBoard 3 4) 6) := by sorry

theorem rect_4x4_card : tilingCount (rectBoard 4 4) = 36 := by sorry

theorem rect_4x4_upFlipCount : upFlipCount (rectBoard 4 4) = 70 := by sorry

theorem rect_4x4_rankCountList :
    rankCountList (rectBoard 4 4) 10 = [1, 1, 2, 5, 6, 6, 6, 5, 2, 1, 1] := by sorry

theorem rect_4x4_symmetric : IsSymmetric (rankCountList (rectBoard 4 4) 10) := by sorry

theorem rect_4x4_unimodal : IsUnimodal (rankCountList (rectBoard 4 4) 10) := by sorry

theorem rect_4x4_flat_top :
    tilingRankCount (rectBoard 4 4) 4 = 6 ∧
    tilingRankCount (rectBoard 4 4) 5 = 6 ∧
    tilingRankCount (rectBoard 4 4) 6 = 6 := by sorry

theorem rect_3x6_upFlipCount : upFlipCount (rectBoard 3 6) = 78 := by sorry

theorem rect_3x6_rankCountList :
    rankCountList (rectBoard 3 6) 10 = [1, 2, 3, 5, 6, 7, 6, 5, 3, 2, 1] := by sorry

theorem rect_3x6_not_logConcave : ¬ IsLogConcave (rankCountList (rectBoard 3 6) 10) := by sorry

theorem S_3_block_stack :
    S 3 = blockPoly 5 + blockPoly 4 + blockPoly 3 + 2 * blockPoly 2 + blockPoly 1 + blockPoly 0 := by sorry

theorem rect_3x8_rankCountList :
    rankCountList (rectBoard 3 8) 14 =
      [1, 3, 5, 9, 13, 16, 19, 21, 19, 16, 13, 9, 5, 3, 1] := by sorry

theorem rect_3x8_not_logConcave : ¬ IsLogConcave (rankCountList (rectBoard 3 8) 14) := by sorry

theorem S_4_block_stack :
    S 4 = blockPoly 7 + 2 * blockPoly 6 + 2 * blockPoly 5 + 4 * blockPoly 4 +
      4 * blockPoly 3 + 3 * blockPoly 2 + 3 * blockPoly 1 + 2 * blockPoly 0 := by sorry

theorem rect_4x6_card : tilingCount (rectBoard 4 6) = 281 := by sorry

theorem rect_4x6_rankCountList :
    rankCountList (rectBoard 4 6) 18 =
      [1, 2, 3, 7, 11, 16, 24, 31, 35, 35, 34, 29, 20, 14, 10, 5, 2, 1, 1] := by sorry

theorem rect_4x6_unimodal : IsUnimodal (rankCountList (rectBoard 4 6) 18) := by sorry

theorem rect_4x6_not_symmetric : ¬ IsSymmetric (rankCountList (rectBoard 4 6) 18) := by sorry

theorem staircase40_isYoungBoard : IsYoungBoard staircase40 := by sorry

theorem staircase40_card_cells : staircase40.card = 40 := by sorry

theorem staircase40_card_tilings : tilingCount staircase40 = 580 := by sorry

theorem staircase40_rankCountList :
    rankCountList staircase40 26 =
      [1, 1, 2, 5, 8, 11, 16, 23, 29, 34, 40, 47, 49, 48, 49, 47, 40, 34, 29, 23, 16, 11, 8, 5, 2, 1, 1] := by sorry

theorem staircase40_dip :
    tilingRankCount staircase40 11 = 47 ∧
    tilingRankCount staircase40 12 = 49 ∧
    tilingRankCount staircase40 13 = 48 ∧
    tilingRankCount staircase40 14 = 49 ∧
    tilingRankCount staircase40 15 = 47 := by sorry

theorem staircase40_not_unimodal : ¬ IsUnimodal (rankCountList staircase40 26) := by sorry

theorem exists_nonunimodal_youngBoard :
    ∃ (parts : List ℕ) (M : ℕ),
      IsYoungBoard (youngBoard parts) ∧
      Nonempty (Tiling (youngBoard parts)) ∧
      ¬ IsUnimodal (rankCountList (youngBoard parts) M) := by sorry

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
    (∀ k : ℕ, IsEmpty (Tiling (rectBoard 3 (2 * k + 1)))) := by sorry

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
          (x.idx.val + 1 = y.idx.val ∨ y.idx.val + 1 = x.idx.val)))) := by sorry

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
      0 < eventFreeCount k j ∧ (D k).coeff ((j + 1 : ℕ) : ℤ) < (D k).coeff (j : ℤ)) := by sorry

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
      (M 1 1 * M 2 2 - M 1 2 * M 2 1) = blockPoly 2 → False) := by sorry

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
      ¬ IsUnimodal (rankCountList staircase40 26)) := by sorry

end DominoFlipsChallenge
