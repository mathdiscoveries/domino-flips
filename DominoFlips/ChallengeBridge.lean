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
public import DominoFlips.PaperDraft2


/-!
# Bridge from `DominoFlips` to Self-Contained `DominoFlips.Challenge` Specifications

Defines the exact same specification symbols as `Challenge.lean` under `DominoFlips.Challenge`
and proves all 5 of 5 compared main theorems directly from `DominoFlips.PaperDraft2`.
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

/-! ## Private Translation Equivalences to `DominoFlips` -/

private def dominoEquiv : Domino ≃ DominoFlips.Domino where
  toFun
    | .horiz r c => .horiz r c
    | .vert r c => .vert r c
  invFun
    | .horiz r c => .horiz r c
    | .vert r c => .vert r c
  left_inv
    | .horiz _ _ => rfl
    | .vert _ _ => rfl
  right_inv
    | .horiz _ _ => rfl
    | .vert _ _ => rfl

private theorem domino_cells_eq (d : Domino) :
    (dominoEquiv d).cells = d.cells := by
  cases d <;> rfl

private theorem rectBoard_eq (m n : ℕ) : rectBoard m n = DominoFlips.rectBoard m n := rfl
private theorem staircase40_eq : staircase40 = DominoFlips.staircase40 := rfl
private theorem isYoungBoard_iff (B : Board) : IsYoungBoard B ↔ DominoFlips.IsYoungBoard B := Iff.rfl
private theorem qPow_eq (n : ℤ) : qPow n = DominoFlips.qPow n := rfl
private theorem uPoly_eq : uPoly = DominoFlips.uPoly := rfl
private theorem cPoly_eq : cPoly = DominoFlips.cPoly := rfl
private theorem blockPoly_eq (j : ℕ) : blockPoly j = DominoFlips.blockPoly j := rfl
private theorem Tmat_eq : Tmat = DominoFlips.Tmat := rfl
private theorem isSymmLP_iff (p : LPoly) : IsSymmLP p ↔ DominoFlips.IsSymmLP p := Iff.rfl
private theorem isBlockNonneg_iff (p : LPoly) : IsBlockNonneg p ↔ DominoFlips.IsBlockNonneg p := Iff.rfl

private theorem domino_vertWeight_eq (d : Domino) :
    (dominoEquiv d).vertWeight = d.vertWeight := by
  cases d <;> rfl

private theorem hPair_map (r c : ℕ) :
    (hPair r c).map dominoEquiv.toEmbedding = DominoFlips.hPair r c := by
  ext d; simp [hPair, DominoFlips.hPair, dominoEquiv]

private theorem vPair_map (r c : ℕ) :
    (vPair r c).map dominoEquiv.toEmbedding = DominoFlips.vPair r c := by
  ext d; simp [vPair, DominoFlips.vPair, dominoEquiv]

private def tilingToLib {B : Board} (T : Tiling B) : DominoFlips.Tiling B where
  doms := T.doms.map dominoEquiv.toEmbedding
  subset_board := by
    intro d hd
    rcases Finset.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
    simpa only [Equiv.toEmbedding_apply, domino_cells_eq] using T.subset_board d₀ hd₀
  pairwise_disjoint := by
    intro d₁ hd₁ d₂ hd₂ hne
    rcases Finset.mem_map.mp hd₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_map.mp hd₂ with ⟨a₂, ha₂, rfl⟩
    have hne' : a₁ ≠ a₂ := fun h => hne (by subst h; rfl)
    change Disjoint (dominoEquiv a₁).cells (dominoEquiv a₂).cells
    rw [domino_cells_eq, domino_cells_eq]
    exact T.pairwise_disjoint ha₁ ha₂ hne'
  biUnion_eq := by
    refine Eq.trans ?_ T.biUnion_eq
    ext cell
    simp only [Finset.mem_biUnion, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, hc⟩
      exact ⟨d, hd, by rwa [← domino_cells_eq]⟩
    · rintro ⟨d, hd, hc⟩
      exact ⟨dominoEquiv d, ⟨d, hd, rfl⟩, by rwa [domino_cells_eq]⟩

private def tilingOfLib {B : Board} (T : DominoFlips.Tiling B) : Tiling B where
  doms := T.doms.map dominoEquiv.symm.toEmbedding
  subset_board := by
    intro d hd
    rcases Finset.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
    have h := T.subset_board d₀ hd₀
    have hc : (dominoEquiv.symm d₀).cells = d₀.cells := by cases d₀ <;> rfl
    simpa only [Equiv.toEmbedding_apply, hc] using h
  pairwise_disjoint := by
    intro d₁ hd₁ d₂ hd₂ hne
    rcases Finset.mem_map.mp hd₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_map.mp hd₂ with ⟨a₂, ha₂, rfl⟩
    have hne' : a₁ ≠ a₂ := fun h => hne (by subst h; rfl)
    have hc1 : (dominoEquiv.symm a₁).cells = a₁.cells := by cases a₁ <;> rfl
    have hc2 : (dominoEquiv.symm a₂).cells = a₂.cells := by cases a₂ <;> rfl
    change Disjoint (dominoEquiv.symm a₁).cells (dominoEquiv.symm a₂).cells
    rw [hc1, hc2]
    exact T.pairwise_disjoint ha₁ ha₂ hne'
  biUnion_eq := by
    refine Eq.trans ?_ T.biUnion_eq
    ext cell
    have hc : ∀ d₀ : DominoFlips.Domino, (dominoEquiv.symm d₀).cells = d₀.cells := by
      intro d₀; cases d₀ <;> rfl
    simp only [Finset.mem_biUnion, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, hmem⟩
      exact ⟨d, hd, by rwa [← hc d]⟩
    · rintro ⟨d, hd, hmem⟩
      exact ⟨dominoEquiv.symm d, ⟨d, hd, rfl⟩, by rwa [hc d]⟩

private def tilingEquiv (B : Board) : Tiling B ≃ DominoFlips.Tiling B where
  toFun := tilingToLib
  invFun := tilingOfLib
  left_inv T := by
    cases T
    simp only [tilingToLib, tilingOfLib, Tiling.mk.injEq, Finset.map_map]
    ext d; simp
  right_inv T := by
    apply DominoFlips.Tiling.ext
    simp only [tilingToLib, tilingOfLib, Finset.map_map]
    ext d; simp

private theorem tiling_psi_eq {B : Board} (T : Tiling B) :
    (tilingEquiv B T).psi = T.psi := by
  simp only [DominoFlips.Tiling.psi, Tiling.psi, tilingEquiv, Equiv.coe_fn_mk, tilingToLib,
    Finset.sum_map, Equiv.toEmbedding_apply, domino_vertWeight_eq]

private theorem upFlipAt_iff {B : Board} (r c : ℕ) (T₁ T₂ : Tiling B) :
    UpFlipAt B r c T₁ T₂ ↔ DominoFlips.UpFlipAt B r c (tilingEquiv B T₁) (tilingEquiv B T₂) := by
  unfold UpFlipAt DominoFlips.UpFlipAt
  have hblue : isBlue r c = DominoFlips.isBlue r c := rfl
  rw [hblue]
  have hmap_sub : ∀ s t : Finset Domino,
      s.map dominoEquiv.toEmbedding ⊆ t.map dominoEquiv.toEmbedding ↔ s ⊆ t := fun s t => by
    simp [Finset.map_subset_map]
  have hmap_eq : ∀ s t : Finset Domino,
      s.map dominoEquiv.toEmbedding = t.map dominoEquiv.toEmbedding ↔ s = t := fun s t => by
    simp [Finset.map_inj]
  have hmap_sdiff : ∀ s t : Finset Domino,
      (s \ t).map dominoEquiv.toEmbedding =
        s.map dominoEquiv.toEmbedding \ t.map dominoEquiv.toEmbedding := fun s t => by
    ext x; simp
  have hmap_union : ∀ s t : Finset Domino,
      (s ∪ t).map dominoEquiv.toEmbedding =
        s.map dominoEquiv.toEmbedding ∪ t.map dominoEquiv.toEmbedding := fun s t =>
    Finset.map_union ..
  split_ifs
  · simp only [tilingEquiv, Equiv.coe_fn_mk, tilingToLib, ← hPair_map, ← vPair_map,
      ← hmap_sdiff, ← hmap_union, hmap_sub, hmap_eq]
  · simp only [tilingEquiv, Equiv.coe_fn_mk, tilingToLib, ← hPair_map, ← vPair_map,
      ← hmap_sdiff, ← hmap_union, hmap_sub, hmap_eq]

private theorem upFlip_iff {B : Board} (T₁ T₂ : Tiling B) :
    UpFlip B T₁ T₂ ↔ DominoFlips.UpFlip B (tilingEquiv B T₁) (tilingEquiv B T₂) := by
  simp only [UpFlip, DominoFlips.UpFlip, upFlipAt_iff]

private theorem upFlipPath_iff {B : Board} {n : ℕ} {T₁ T₂ : Tiling B} :
    UpFlipPath B n T₁ T₂ ↔ DominoFlips.UpFlipPath B n (tilingEquiv B T₁) (tilingEquiv B T₂) := by
  constructor
  · intro h
    induction h with
    | refl T => exact .refl _
    | step h1 _ ih => exact .step ((upFlip_iff _ _).mp h1) ih
  · intro h
    generalize hA : tilingEquiv B T₁ = A at h
    generalize hB : tilingEquiv B T₂ = C at h
    induction h generalizing T₁ T₂ with
    | refl _ =>
      have : T₁ = T₂ := (tilingEquiv B).injective (hA.trans hB.symm)
      subst this; exact .refl _
    | @step m X Y Z hxy hyz ih =>
      subst hA; subst hB
      have h1 : UpFlip B T₁ ((tilingEquiv B).symm Y) := by
        rw [upFlip_iff, Equiv.apply_symm_apply]; exact hxy
      exact .step h1 (ih (Equiv.apply_symm_apply _ Y) rfl)

private theorem isMinimal_iff {B : Board} (T : Tiling B) :
    IsMinimalTiling B T ↔ DominoFlips.IsMinimalTiling B (tilingEquiv B T) := by
  constructor
  · intro h T' hf
    exact h ((tilingEquiv B).symm T') ((upFlip_iff _ _).mpr (by simpa using hf))
  · intro h T' hf
    exact h (tilingEquiv B T') ((upFlip_iff _ _).mp hf)

private theorem natCard_tiling_eq (B : Board) :
    Nat.card (Tiling B) = Fintype.card (DominoFlips.Tiling B) := by
  rw [Nat.card_congr (tilingEquiv B), Nat.card_eq_fintype_card]

private theorem tilingRankCount_eq (B : Board) (k : ℕ) :
    tilingRankCount B k = DominoFlips.tilingRankCount B k := by
  classical
  unfold tilingRankCount DominoFlips.tilingRankCount
  have e :
      {T : Tiling B // ∃ T₀ : Tiling B, (∀ T' : Tiling B, IsMinimalTiling B T' ↔ T' = T₀) ∧
        UpFlipPath B k T₀ T} ≃
      {T : DominoFlips.Tiling B // ∃ T₀ : DominoFlips.Tiling B,
        (∀ T' : DominoFlips.Tiling B, DominoFlips.IsMinimalTiling B T' ↔ T' = T₀) ∧
        DominoFlips.UpFlipPath B k T₀ T} :=
    Equiv.subtypeEquiv (tilingEquiv B) fun T => by
      constructor
      · rintro ⟨T₀, huniq, hpath⟩
        refine ⟨tilingEquiv B T₀, fun T' => ?_, upFlipPath_iff.mp hpath⟩
        have := huniq ((tilingEquiv B).symm T')
        rw [isMinimal_iff, Equiv.apply_symm_apply] at this
        simpa [Equiv.symm_apply_eq] using this
      · rintro ⟨T₀, huniq, hpath⟩
        refine ⟨(tilingEquiv B).symm T₀, fun T' => ?_, upFlipPath_iff.mpr (by simpa using hpath)⟩
        have := huniq (tilingEquiv B T')
        rw [← isMinimal_iff] at this
        simpa [Equiv.eq_symm_apply] using this
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem rankCountList_eq (B : Board) (maxRank : ℕ) :
    rankCountList B maxRank = DominoFlips.rankCountList B maxRank := by
  simp only [rankCountList, DominoFlips.rankCountList, tilingRankCount_eq]

private theorem upFlipCount_eq (B : Board) :
    upFlipCount B = DominoFlips.upFlipCount B := by
  classical
  unfold upFlipCount DominoFlips.upFlipCount
  have e :
      {p : Tiling B × Tiling B // UpFlip B p.1 p.2} ≃
      {p : DominoFlips.Tiling B × DominoFlips.Tiling B // DominoFlips.UpFlip B p.1 p.2} :=
    Equiv.subtypeEquiv (Equiv.prodCongr (tilingEquiv B) (tilingEquiv B)) fun p =>
      upFlip_iff p.1 p.2
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem rankPolyReal_eq (B : Board) (maxRank : ℕ) :
    rankPolyReal B maxRank = DominoFlips.rankPolyReal B maxRank := by
  simp only [rankPolyReal, DominoFlips.rankPolyReal, tilingRankCount_eq]

private theorem isUnimodal_iff (l : List ℕ) :
    IsUnimodal l ↔ DominoFlips.IsUnimodal l := Iff.rfl

private theorem isSymmetric_iff (l : List ℕ) :
    IsSymmetric l ↔ DominoFlips.IsSymmetric l := Iff.rfl

private theorem isLogConcave_iff (l : List ℕ) :
    IsLogConcave l ↔ DominoFlips.IsLogConcave l := Iff.rfl

private def triEquiv : Tri ≃ DominoFlips.Tri where
  toFun
    | .neg => .neg
    | .zero => .zero
    | .pos => .pos
  invFun
    | .neg => .neg
    | .zero => .zero
    | .pos => .pos
  left_inv | .neg => rfl | .zero => rfl | .pos => rfl
  right_inv | .neg => rfl | .zero => rfl | .pos => rfl

private theorem tri_toInt_eq (t : Tri) : (triEquiv t).toInt = t.toInt := by
  cases t <;> rfl

private theorem tri_toNat_eq (t : Tri) : (triEquiv t).toNat = t.toNat := by
  cases t <;> rfl

private def width3VecEquiv (k : ℕ) : Width3Vec k ≃ DominoFlips.Width3Vec k where
  toFun v :=
    { val := fun p => triEquiv (v.val p)
      bond := fun i hi hne => by
        dsimp only at hne
        have hne' : v.val ⟨2 * i + 1, Nat.lt_of_succ_lt hi⟩ ≠ .zero := fun h =>
          hne (by rw [h]; rfl)
        rcases v.bond i hi hne' with ⟨h1, h2⟩
        exact ⟨congrArg triEquiv h1, congrArg triEquiv h2⟩ }
  invFun v :=
    { val := fun p => triEquiv.symm (v.val p)
      bond := fun i hi hne => by
        dsimp only at hne
        have hne' : v.val ⟨2 * i + 1, by omega⟩ ≠ .zero := fun h =>
          hne (by rw [h]; rfl)
        rcases v.bond i hi hne' with ⟨h1, h2⟩
        exact ⟨congrArg triEquiv.symm h1, congrArg triEquiv.symm h2⟩ }
  left_inv v := by
    cases v; dsimp only; congr 1; funext p; exact triEquiv.symm_apply_apply _
  right_inv v := by
    apply DominoFlips.Width3Vec.ext; intro p; exact triEquiv.apply_symm_apply _

private theorem width3Vec_coordSum_eq {k : ℕ} (v : Width3Vec k) :
    (width3VecEquiv k v).coordSum = v.coordSum := by
  simp only [DominoFlips.Width3Vec.coordSum, Width3Vec.coordSum, width3VecEquiv,
    Equiv.coe_fn_mk, tri_toInt_eq]

private theorem width3Vec_botVec_eq (k : ℕ) :
    width3VecEquiv k (Width3Vec.botVec k) = DominoFlips.Width3Vec.botVec k := by
  apply DominoFlips.Width3Vec.ext; intro p; rfl

private theorem width3Vec_le_iff {k : ℕ} (v w : Width3Vec k) :
    v.le w ↔ width3VecEquiv k v ≤ width3VecEquiv k w := by
  simp only [Width3Vec.le, DominoFlips.Width3Vec.le_iff]
  refine forall_congr' fun p => ?_
  change (v.val p).toNat ≤ (w.val p).toNat ↔ (triEquiv (v.val p)).toNat ≤ (triEquiv (w.val p)).toNat
  simp only [tri_toNat_eq]

private theorem width3Vec_unitStepUp_iff {k : ℕ} (v w : Width3Vec k) :
    Width3Vec.UnitStepUp v w ↔ DominoFlips.Width3Vec.UnitStepUp (width3VecEquiv k v) (width3VecEquiv k w) := by
  unfold Width3Vec.UnitStepUp DominoFlips.Width3Vec.UnitStepUp
  refine exists_congr fun p => ?_
  simp only [width3VecEquiv, Equiv.coe_fn_mk, tri_toInt_eq, triEquiv.apply_eq_iff_eq]

private theorem width3Vec_covBy_iff {k : ℕ} (v w : Width3Vec k) :
    v.covBy w ↔ width3VecEquiv k v ⋖ width3VecEquiv k w := by
  rw [covBy_iff_lt_and_eq_or_eq]
  unfold Width3Vec.covBy
  constructor
  · rintro ⟨hle, hne, hmid⟩
    have hlt : width3VecEquiv k v < width3VecEquiv k w :=
      lt_of_le_of_ne ((width3Vec_le_iff v w).mp hle) (fun h => hne ((width3VecEquiv k).injective h))
    refine ⟨hlt, fun c hvc hcw => ?_⟩
    have h1 : v.le ((width3VecEquiv k).symm c) :=
      (width3Vec_le_iff _ _).mpr (by simpa using hvc)
    have h2 : ((width3VecEquiv k).symm c).le w :=
      (width3Vec_le_iff _ _).mpr (by simpa using hcw)
    rcases hmid _ h1 h2 with h | h
    · left; exact (Equiv.symm_apply_eq _).mp h
    · right; exact (Equiv.symm_apply_eq _).mp h
  · rintro ⟨hlt, hmid⟩
    refine ⟨(width3Vec_le_iff v w).mpr (le_of_lt hlt),
      fun h => ne_of_lt hlt (congrArg (width3VecEquiv k) h), fun u hvu huw => ?_⟩
    rcases hmid (width3VecEquiv k u) ((width3Vec_le_iff v u).mp hvu) ((width3Vec_le_iff u w).mp huw) with h | h
    · left; exact (width3VecEquiv k).injective h
    · right; exact (width3VecEquiv k).injective h

private theorem S_eq (k : ℕ) : S k = DominoFlips.S k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [S, DominoFlips.S]
    refine Fintype.sum_equiv (width3VecEquiv (k + 1)) _ _ fun v => ?_
    rw [width3Vec_coordSum_eq]; rfl

private theorem D_eq (k : ℕ) : D k = DominoFlips.D k := by
  cases k with
  | zero => rfl
  | succ k => simp only [D, DominoFlips.D, S_eq]

private theorem V_eq (k : ℕ) : V k = DominoFlips.V k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      simp only [V, DominoFlips.V, ih (n + 1) (by omega), ih n (by omega)]
      rfl

private def hexElemEquiv (k : ℕ) : HexagonElem k ≃ DominoFlips.HexagonElem k where
  toFun x := ⟨x.idx, x.top⟩
  invFun x := ⟨x.idx, x.top⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem hexLe_iff {k : ℕ} (x y : HexagonElem k) :
    hexLe x y ↔ hexElemEquiv k x ≤ hexElemEquiv k y := by
  change hexLe x y ↔ DominoFlips.hexLe (hexElemEquiv k x) (hexElemEquiv k y)
  unfold hexLe DominoFlips.hexLe
  simp only [hexElemEquiv, Equiv.coe_fn_mk, DominoFlips.HexagonElem.mk.injEq]
  have heq : x = y ↔ x.idx = y.idx ∧ x.top = y.top := by
    cases x; cases y; simp
  rw [heq]

private theorem hexCovBy_iff {k : ℕ} (x y : HexagonElem k) :
    hexCovBy x y ↔ hexElemEquiv k x ⋖ hexElemEquiv k y := by
  rw [covBy_iff_lt_and_eq_or_eq]
  unfold hexCovBy
  constructor
  · rintro ⟨hle, hne, hmid⟩
    refine ⟨lt_of_le_of_ne ((hexLe_iff x y).mp hle) (fun h => hne ((hexElemEquiv k).injective h)),
      fun z hxz hzy => ?_⟩
    rcases hmid ((hexElemEquiv k).symm z) ((hexLe_iff _ _).mpr (by simpa using hxz))
        ((hexLe_iff _ _).mpr (by simpa using hzy)) with h | h
    · left; exact (Equiv.symm_apply_eq _).mp h
    · right; exact (Equiv.symm_apply_eq _).mp h
  · rintro ⟨hlt, hmid⟩
    refine ⟨(hexLe_iff x y).mpr (le_of_lt hlt),
      fun h => ne_of_lt hlt (congrArg (hexElemEquiv k) h), fun z hxz hzy => ?_⟩
    rcases hmid (hexElemEquiv k z) ((hexLe_iff x z).mp hxz) ((hexLe_iff z y).mp hzy) with h | h
    · left; exact (hexElemEquiv k).injective h
    · right; exact (hexElemEquiv k).injective h

private def hexIdealEquiv (k : ℕ) : HexOrderIdeal k ≃ DominoFlips.HexOrderIdeal k where
  toFun I :=
    { elems := I.elems.map (hexElemEquiv k).toEmbedding
      lower := fun x y hy hle => by
        rcases Finset.mem_map.mp hy with ⟨y₀, hy₀, rfl⟩
        have hle' : hexLe ((hexElemEquiv k).symm x) y₀ :=
          (hexLe_iff _ _).mpr (by simpa using hle)
        exact Finset.mem_map.mpr ⟨(hexElemEquiv k).symm x, I.lower _ _ hy₀ hle', by simp⟩ }
  invFun I :=
    { elems := I.elems.map (hexElemEquiv k).symm.toEmbedding
      lower := fun x y hy hle => by
        rcases Finset.mem_map.mp hy with ⟨y₀, hy₀, rfl⟩
        have hle' : hexElemEquiv k x ≤ y₀ := by
          have := (hexLe_iff x ((hexElemEquiv k).symm y₀)).mp hle
          simpa using this
        exact Finset.mem_map.mpr ⟨hexElemEquiv k x, I.lower _ _ hy₀ hle', by simp⟩ }
  left_inv I := by
    cases I; simp only [HexOrderIdeal.mk.injEq, Finset.map_map]; ext x; simp
  right_inv I := by
    apply DominoFlips.HexOrderIdeal.ext; simp only [Finset.map_map]; ext x; simp

private def stepWordEquiv (m : ℕ) : StepWord m ≃ DominoFlips.StepWord m where
  toFun y :=
    { val := fun p => triEquiv (y.val p)
      even_nonzero := fun p hp h0 => y.even_nonzero p hp (by cases h : y.val p <;> simp_all [triEquiv]) }
  invFun y :=
    { val := fun p => triEquiv.symm (y.val p)
      even_nonzero := fun p hp h0 => y.even_nonzero p hp (by cases h : y.val p <;> simp_all [triEquiv]) }
  left_inv y := by
    cases y; simp only [StepWord.mk.injEq]; funext p; exact triEquiv.symm_apply_apply _
  right_inv y := by
    apply DominoFlips.StepWord.ext; funext p; exact triEquiv.apply_symm_apply _

private theorem stepWord_prefixHeight_eq {m : ℕ} (y : StepWord m) (r : ℕ) :
    (stepWordEquiv m y).prefixHeight r = y.prefixHeight r := by
  simp only [DominoFlips.StepWord.prefixHeight, StepWord.prefixHeight, stepWordEquiv,
    Equiv.coe_fn_mk, tri_toInt_eq]

private theorem stepWord_endHeight_eq {m : ℕ} (y : StepWord m) :
    (stepWordEquiv m y).endHeight = y.endHeight :=
  stepWord_prefixHeight_eq y m

private theorem stepWord_admissible_iff {m : ℕ} (y : StepWord m) :
    y.Admissible ↔ (stepWordEquiv m y).Admissible := by
  unfold StepWord.Admissible DominoFlips.StepWord.Admissible
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  have h0 : (stepWordEquiv m y).val ⟨p, by omega⟩ = triEquiv (y.val ⟨p, Nat.lt_of_succ_lt hp⟩) := rfl
  have h1 : (stepWordEquiv m y).val ⟨p + 1, hp⟩ = triEquiv (y.val ⟨p + 1, hp⟩) := rfl
  rw [stepWord_prefixHeight_eq, h0, h1]
  have epos : ∀ t : Tri, triEquiv t = .pos ↔ t = .pos := fun t => by cases t <;> decide
  have eneg : ∀ t : Tri, triEquiv t = .neg ↔ t = .neg := fun t => by cases t <;> decide
  simp only [epos, eneg]

private theorem eventA_iff {m : ℕ} (y : StepWord m) (p : ℕ) :
    EventA y p ↔ DominoFlips.EventA (stepWordEquiv m y) p := by
  unfold EventA DominoFlips.EventA
  refine exists_congr fun hp => ?_
  rw [stepWord_prefixHeight_eq]
  have e0 : ∀ t : Tri, triEquiv t = .zero ↔ t = .zero := fun t => by cases t <;> decide
  have en : ∀ t : Tri, triEquiv t = .neg ↔ t = .neg := fun t => by cases t <;> decide
  simp only [stepWordEquiv, Equiv.coe_fn_mk, e0, en]

private theorem eventB_iff {m : ℕ} (y : StepWord m) (p : ℕ) :
    EventB y p ↔ DominoFlips.EventB (stepWordEquiv m y) p := by
  unfold EventB DominoFlips.EventB
  refine exists_congr fun hp => ?_
  rw [stepWord_prefixHeight_eq]
  have e0 : ∀ t : Tri, triEquiv t = .zero ↔ t = .zero := fun t => by cases t <;> decide
  have ep : ∀ t : Tri, triEquiv t = .pos ↔ t = .pos := fun t => by cases t <;> decide
  simp only [stepWordEquiv, Equiv.coe_fn_mk, e0, ep]

private theorem eventT_iff {m : ℕ} (y : StepWord m) (p : ℕ) :
    EventT y p ↔ DominoFlips.EventT (stepWordEquiv m y) p := by
  unfold EventT DominoFlips.EventT
  refine exists_congr fun hp2 => ?_
  rw [stepWord_prefixHeight_eq]
  have e0 : ∀ t : Tri, triEquiv t = .zero ↔ t = .zero := fun t => by cases t <;> decide
  have ep : ∀ t : Tri, triEquiv t = .pos ↔ t = .pos := fun t => by cases t <;> decide
  have en : ∀ t : Tri, triEquiv t = .neg ↔ t = .neg := fun t => by cases t <;> decide
  simp only [stepWordEquiv, Equiv.coe_fn_mk, e0, ep, en]

private theorem eventT'_iff {m : ℕ} (y : StepWord m) (p : ℕ) :
    EventT' y p ↔ DominoFlips.EventT' (stepWordEquiv m y) p := by
  unfold EventT' DominoFlips.EventT'
  have e0 : ∀ t : Tri, triEquiv t = .zero ↔ t = .zero := fun t => by cases t <;> decide
  have en : ∀ t : Tri, triEquiv t = .neg ↔ t = .neg := fun t => by cases t <;> decide
  constructor
  · rintro ⟨i0, i1, i2, h0, h1, h2, hp, hodd, hph, hv0, hv2, hv1⟩
    have h3 : 3 ≤ m := by omega
    refine ⟨h3, by omega, hodd, by rw [stepWord_prefixHeight_eq]; exact hph, ?_, ?_, ?_⟩
    · have hi0 : (⟨m - 3, by omega⟩ : Fin m) = i0 := Fin.ext (by dsimp; omega)
      rw [hi0]; exact (en _).mpr hv0
    · have hi2 : (⟨m - 1, by omega⟩ : Fin m) = i2 := Fin.ext (by dsimp; omega)
      rw [hi2]; exact (en _).mpr hv2
    · have hi1 : (⟨m - 2, by omega⟩ : Fin m) = i1 := Fin.ext (by dsimp; omega)
      rw [hi1]; rcases hv1 with h | h <;> [left; right]
      · exact (en _).mpr h
      · exact (e0 _).mpr h
  · rintro ⟨h3, hp, hodd, hph, hv0, hv2, hv1⟩
    refine ⟨⟨m - 3, by omega⟩, ⟨m - 2, by omega⟩, ⟨m - 1, by omega⟩,
      by dsimp; omega, by dsimp; omega, by dsimp; omega, hp, hodd,
      by rw [← stepWord_prefixHeight_eq]; exact hph,
      (en _).mp hv0, (en _).mp hv2, ?_⟩
    rcases hv1 with h | h <;> [left; right]
    · exact (en _).mp h
    · exact (e0 _).mp h

private theorem eventFree_iff {m : ℕ} (y : StepWord m) :
    y.EventFree ↔ (stepWordEquiv m y).EventFree := by
  unfold StepWord.EventFree DominoFlips.StepWord.EventFree HasEvent DominoFlips.HasEvent
  simp only [eventA_iff, eventB_iff, eventT_iff, eventT'_iff]

private theorem satisfiesCond14_iff {k' : ℕ} (y : StepWord (2 * k' + 3)) :
    y.SatisfiesCond14 ↔ (stepWordEquiv (2 * k' + 3) y).SatisfiesCond14 := by
  unfold StepWord.SatisfiesCond14 DominoFlips.StepWord.SatisfiesCond14
  have e0 : ∀ t : Tri, triEquiv t = .zero ↔ t = .zero := fun t => by cases t <;> decide
  have ep : ∀ t : Tri, triEquiv t = .pos ↔ t = .pos := fun t => by cases t <;> decide
  have en : ∀ t : Tri, triEquiv t = .neg ↔ t = .neg := fun t => by cases t <;> decide
  simp only [stepWord_prefixHeight_eq, stepWord_endHeight_eq]
  simp only [stepWordEquiv, Equiv.coe_fn_mk, e0, ep, en]

private theorem eventFreeCount_eq (k j : ℕ) :
    eventFreeCount k j = DominoFlips.eventFreeCount k j := by
  classical
  unfold eventFreeCount DominoFlips.eventFreeCount
  refine Finset.card_bij (fun y _ => stepWordEquiv (2 * k - 1) y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨(stepWord_admissible_iff y).mp hy.1, (eventFree_iff y).mp hy.2.1,
      (stepWord_endHeight_eq y).trans hy.2.2⟩
  · intro y₁ _ y₂ _ h; exact (stepWordEquiv (2 * k - 1)).injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨(stepWordEquiv (2 * k - 1)).symm y, ?_, Equiv.apply_symm_apply _ y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(stepWord_admissible_iff _).mpr (by simpa using hy.1),
      (eventFree_iff _).mpr (by simpa using hy.2.1),
      by rw [← stepWord_endHeight_eq]; simpa using hy.2.2⟩

private theorem width3BlockMult_eq (k j : ℕ) :
    width3BlockMult k j = DominoFlips.width3BlockMult k j := by
  simp only [width3BlockMult, DominoFlips.width3BlockMult, eventFreeCount_eq]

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
  have h := DominoFlips.paper_thm1_width3_main
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    have hk' := h.1 k hk
    simpa only [rectBoard_eq, tilingRankCount_eq, rankCountList_eq, isSymmetric_iff,
      isUnimodal_iff, S_eq, qPow_eq, blockPoly_eq, width3BlockMult_eq] using hk'
  · intro n hn hev
    simpa only [rectBoard_eq, tilingRankCount_eq, rankCountList_eq, isSymmetric_iff,
      isUnimodal_iff] using h.2.1 n hn hev
  · intro m hm hev
    simpa only [rectBoard_eq, tilingRankCount_eq, rankCountList_eq, isSymmetric_iff,
      isUnimodal_iff] using h.2.2.1 m hm hev
  · intro k
    have he := h.2.2.2 k
    exact ⟨fun T => he.false (tilingEquiv _ T)⟩

/-- **Proposition 2 (Slice Lattice `L_k`, Exact Generating Function, and Hexagon Poset `P_k`)**:
witnesses the existential equivalences `e, f` in `Challenge.lean` via the named maps
`tilingToVec` and `vecToHexIdeal`. -/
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
  have h := DominoFlips.paper_prop2_slice_lattice
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [rectBoard_eq]
    have h1 := h.1 k hk
    let e : Tiling (DominoFlips.rectBoard 3 (2 * k)) ≃ Width3Vec k :=
      (tilingEquiv (DominoFlips.rectBoard 3 (2 * k))).trans
        ((DominoFlips.tilingEquivWidth3Vec k).trans (width3VecEquiv k).symm)
    have he_val : ∀ T, width3VecEquiv k (e T) =
        DominoFlips.tilingToVec (tilingEquiv (DominoFlips.rectBoard 3 (2 * k)) T) := fun T => by
      change (width3VecEquiv k) ((width3VecEquiv k).symm
        (DominoFlips.tilingEquivWidth3Vec k (tilingEquiv (DominoFlips.rectBoard 3 (2 * k)) T))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    have he_symm_bot : tilingEquiv (DominoFlips.rectBoard 3 (2 * k)) (e.symm (Width3Vec.botVec k)) =
        DominoFlips.vecToTiling (DominoFlips.Width3Vec.botVec k) := by
      change (tilingEquiv (DominoFlips.rectBoard 3 (2 * k)))
        ((tilingEquiv (DominoFlips.rectBoard 3 (2 * k))).symm
          ((DominoFlips.tilingEquivWidth3Vec k).symm (width3VecEquiv k (Width3Vec.botVec k)))) = _
      rw [Equiv.apply_symm_apply, width3Vec_botVec_eq]
      rfl
    refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
    · intro T₁ T₂
      rw [upFlip_iff, width3Vec_unitStepUp_iff, he_val, he_val]
      exact h1.2.1 _ _
    · intro T₁ T₂
      rw [width3Vec_le_iff, he_val, he_val]
      have hp := h1.2.2.1 (tilingEquiv (DominoFlips.rectBoard 3 (2 * k)) T₁)
        (tilingEquiv (DominoFlips.rectBoard 3 (2 * k)) T₂)
      simpa only [upFlipPath_iff] using hp
    · intro v w
      rw [width3Vec_covBy_iff, width3Vec_unitStepUp_iff]
      exact h1.2.2.2.1 _ _
    · intro T
      have hT := h1.2.2.2.2.1 (tilingEquiv (DominoFlips.rectBoard 3 (2 * k)) T)
      refine ⟨?_, ?_, ?_⟩
      · rw [isMinimal_iff, he_symm_bot]; exact hT.1
      · rw [upFlipPath_iff, he_symm_bot, ← width3Vec_coordSum_eq, he_val]; exact hT.2.1
      · rw [← tiling_psi_eq, ← width3Vec_coordSum_eq, he_val]; exact hT.2.2
    · intro r
      rw [tilingRankCount_eq, h1.2.2.2.2.2 r]
      refine Finset.card_bij (fun v _ => (width3VecEquiv k).symm v) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [← width3Vec_coordSum_eq, Equiv.apply_symm_apply]; exact hv
      · intro v₁ _ v₂ _ heq; exact (width3VecEquiv k).symm.injective heq
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨width3VecEquiv k v, ?_, Equiv.symm_apply_apply _ v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, width3Vec_coordSum_eq]
        exact hv
  · have h2 := h.2.1
    have hS_fun : S = DominoFlips.S := funext S_eq
    have hD_fun : D = DominoFlips.D := funext D_eq
    have hV_fun : V = DominoFlips.V := funext V_eq
    refine ⟨by rw [S_eq]; exact h2.1,
      fun k => by rw [D_eq, S_eq, S_eq]; exact h2.2.1 k,
      by rw [hS_fun]; exact h2.2.2.1,
      fun k => by rw [D_eq, V_eq]; exact h2.2.2.2.1 k,
      fun k => by rw [S_eq, S_eq, S_eq, S_eq]; exact h2.2.2.2.2.1 k,
      by rw [D_eq]; exact h2.2.2.2.2.2.1,
      by rw [D_eq]; exact h2.2.2.2.2.2.2.1,
      fun k hk => by rw [D_eq, D_eq, D_eq]; exact h2.2.2.2.2.2.2.2.1 k hk,
      fun k => by rw [S_eq]; exact h2.2.2.2.2.2.2.2.2.1 k,
      h2.2.2.2.2.2.2.2.2.2.1,
      fun k hk => by simp only [natCard_tiling_eq]; exact h2.2.2.2.2.2.2.2.2.2.2 k hk⟩
  · intro k hk
    have h3 := h.2.2 k hk
    let f : Width3Vec k ≃ HexOrderIdeal k :=
      (width3VecEquiv k).trans ((DominoFlips.width3VecOrderIsoHexIdeal k).toEquiv.trans (hexIdealEquiv k).symm)
    refine ⟨?_, ⟨f, ?_, ?_⟩, ?_⟩
    · rw [Fintype.card_congr (hexElemEquiv k)]; exact h3.1
    · intro v w
      have hmap : ∀ u : Width3Vec k,
          (f u).elems = (DominoFlips.vecToHexIdeal (width3VecEquiv k u)).elems.map
            (hexElemEquiv k).symm.toEmbedding := fun u => rfl
      rw [hmap, hmap, Finset.map_subset_map, width3Vec_le_iff]
      exact h3.2.2.1 (width3VecEquiv k v) (width3VecEquiv k w)
    · intro v
      have hcard : (f v).elems.card = (DominoFlips.vecToHexIdeal (width3VecEquiv k v)).elems.card := by
        change ((DominoFlips.vecToHexIdeal (width3VecEquiv k v)).elems.map
          (hexElemEquiv k).symm.toEmbedding).card = _
        exact Finset.card_map _
      rw [hcard, ← width3Vec_coordSum_eq]
      exact h3.2.2.2.1 (width3VecEquiv k v)
    · intro x y
      rw [hexCovBy_iff]
      exact h3.2.2.2.2 (hexElemEquiv k x) (hexElemEquiv k y)

/-- **Lemma 3 (Admissible UM-Word Model, Event-Free Coefficient-Difference Identities, and Strict Positivity)**:
proves the admissible-word sum formula (`k ≥ 1`) via signed path-matching cancellation and uses it with
the reflection involution `phi` in `DominoFlips/UMWords.lean` to establish the coefficient-difference
identity (`k ≥ 2`), together with the five clauses of `SatisfiesCond14` and the step inequality for `k ≥ 2`.
Strict positivity holds for `j < 2k` when `k = 4` or `k ≥ 6`. -/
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
  have h := DominoFlips.paper_lem3_um_involution
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    classical
    rw [D_eq, h.1 k hk]
    refine (Finset.sum_bij (fun y _ => stepWordEquiv (2 * k - 1) y) ?_ ?_ ?_ ?_).symm
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact (stepWord_admissible_iff y).mp hy
    · intro y₁ _ y₂ _ heq; exact (stepWordEquiv (2 * k - 1)).injective heq
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨(stepWordEquiv (2 * k - 1)).symm y, ?_, Equiv.apply_symm_apply _ y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (stepWord_admissible_iff _).mpr (by simpa using hy)
    · intro y _; rw [stepWord_endHeight_eq]; rfl
  · intro k hk
    simpa only [D_eq, isSymmLP_iff, eventFreeCount_eq, blockPoly_eq] using h.2.1 k hk
  · intro k' y
    have hy := h.2.2.1 k' (stepWordEquiv (2 * k' + 3) y)
    refine ⟨fun ⟨ha, he⟩ r hr => ?_, ?_⟩
    · rw [← stepWord_prefixHeight_eq]
      exact hy.1 ⟨(stepWord_admissible_iff y).mp ha, (eventFree_iff y).mp he⟩ r hr
    · rw [stepWord_admissible_iff, eventFree_iff, satisfiesCond14_iff]
      exact hy.2
  · intro k hk j
    simpa only [eventFreeCount_eq] using h.2.2.2.1 k hk j
  · intro k hk j hj
    simpa only [eventFreeCount_eq, D_eq] using h.2.2.2.2 k hk j hj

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
  have h := DominoFlips.paper_prop4_rect_sym_failures
  refine ⟨?_, ?_, h.2.2⟩
  · intro m n hev hcond
    rw [rectBoard_eq]
    rcases h.1 m n hev hcond with ⟨⟨σ, hσ⟩, hR⟩
    refine ⟨⟨(tilingEquiv (DominoFlips.rectBoard m n)).trans
        (σ.trans (tilingEquiv (DominoFlips.rectBoard m n)).symm), fun T₁ T₂ => ?_⟩, ?_⟩
    · rw [upFlip_iff, upFlip_iff]
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      exact hσ (tilingEquiv (DominoFlips.rectBoard m n) T₁)
        (tilingEquiv (DominoFlips.rectBoard m n) T₂)
    · simpa only [tilingRankCount_eq, rankCountList_eq, isSymmetric_iff] using hR
  · simpa only [rectBoard_eq, rankCountList_eq, rankPolyReal_eq, isLogConcave_iff] using h.2.1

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
  have h := DominoFlips.paper_prop5_worked_and_staircase
  refine ⟨?_, ?_, ?_⟩
  · intro B hY ⟨Tinit⟩
    rcases h.1 B hY ⟨tilingEquiv B Tinit⟩ with ⟨T₀, hmin, huniq, hpath, hpsi, hcard⟩
    refine ⟨(tilingEquiv B).symm T₀, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isMinimal_iff, Equiv.apply_symm_apply]; exact hmin
    · intro T
      rw [isMinimal_iff, huniq, Equiv.eq_symm_apply]
    · intro T
      simpa only [upFlipPath_iff, Equiv.apply_symm_apply] using hpath (tilingEquiv B T)
    · intro T
      have h0 : ((tilingEquiv B).symm T₀).psi = T₀.psi := by
        rw [← tiling_psi_eq, Equiv.apply_symm_apply]
      rw [upFlipPath_iff, Equiv.apply_symm_apply, h0, ← tiling_psi_eq]
      exact hpsi (tilingEquiv B T)
    · intro k
      have h0 : ((tilingEquiv B).symm T₀).psi = T₀.psi := by
        rw [← tiling_psi_eq, Equiv.apply_symm_apply]
      rw [tilingRankCount_eq, hcard k, h0]
      have e :
          {T : Tiling B // T.psi = T₀.psi + (k : ℤ)} ≃
          {T : DominoFlips.Tiling B // T.psi = T₀.psi + (k : ℤ)} :=
        Equiv.subtypeEquiv (tilingEquiv B) fun T => by rw [tiling_psi_eq]
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · simpa only [rectBoard_eq, natCard_tiling_eq, upFlipCount_eq, rankCountList_eq,
      tilingRankCount_eq, isUnimodal_iff, isSymmetric_iff, S_eq, blockPoly_eq] using h.2.1
  · simpa only [staircase40_eq, isYoungBoard_iff, natCard_tiling_eq, rankCountList_eq,
      tilingRankCount_eq, isUnimodal_iff] using h.2.2

end DominoFlips.Challenge
