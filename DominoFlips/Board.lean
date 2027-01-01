/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Ring.Parity

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

/-!
# Core Definitions for Domino Tilings and Chessboard-Oriented Flips

Formalizes finite boards `B : Finset (ℕ × ℕ)`, dominoes, domino tilings, chessboard-oriented
`2 × 2` flips, flip paths, minimal tilings, the universal grading weights `psi` and
`totalHorizWeight`, transpose duality for rectangles, and the exact open conjecture
`DominoUnimodalityConjecture`.

Coordinates `(r, c) : ℕ × ℕ` denote row `r` (from the bottom, `0`-indexed) and column `c`
(from the left, `0`-indexed). A square `(r, c)` is blue when `r + c` is even, so `(0, 0)` is blue.
-/

@[expose] public section

namespace DominoFlips

/-- A finite board is a finite set of unit squares `(r, c)` in `ℕ × ℕ`. -/
abbrev Board := Finset (ℕ × ℕ)

/-- Chessboard colouring: `(r, c)` is blue iff `r + c` is even (`(0, 0)` is blue). -/
def isBlue (r c : ℕ) : Bool := (r + c) % 2 == 0

theorem isBlue_iff (r c : ℕ) : isBlue r c = true ↔ (r + c) % 2 = 0 := by
  simp [isBlue]

theorem isBlue_false_iff (r c : ℕ) : isBlue r c = false ↔ (r + c) % 2 = 1 := by
  simp [isBlue]

theorem isBlue_succ_right (r c : ℕ) : isBlue r (c + 1) = !isBlue r c := by
  simp only [isBlue]
  cases h : (r + c) % 2 with
  | zero =>
    have h1 : (r + (c + 1)) % 2 = 1 := by omega
    simp [h1]
  | succ k =>
    have hk : (r + c) % 2 = 1 := by omega
    have h1 : (r + (c + 1)) % 2 = 0 := by omega
    simp [h1]

theorem isBlue_succ_left (r c : ℕ) : isBlue (r + 1) c = !isBlue r c := by
  simp only [isBlue]
  cases h : (r + c) % 2 with
  | zero =>
    have h1 : (r + 1 + c) % 2 = 1 := by omega
    simp [h1]
  | succ k =>
    have hk : (r + c) % 2 = 1 := by omega
    have h1 : (r + 1 + c) % 2 = 0 := by omega
    simp [h1]

theorem isBlue_swap (r c : ℕ) : isBlue c r = isBlue r c := by
  simp [isBlue, Nat.add_comm]

/-- The `m × n` rectangular board (`m` rows `0..m-1`, `n` columns `0..n-1`). -/
def rectBoard (m n : ℕ) : Board :=
  (Finset.range m) ×ˢ (Finset.range n)

theorem mem_rectBoard {m n r c : ℕ} : (r, c) ∈ rectBoard m n ↔ r < m ∧ c < n := by
  simp [rectBoard]

theorem card_rectBoard (m n : ℕ) : (rectBoard m n).card = m * n := by
  simp [rectBoard]

/-- The left-justified board with `parts[r]` squares in row `r`. Weakly decreasing row lengths give a Young diagram. -/
def youngBoard (parts : List ℕ) : Board :=
  (Finset.range parts.length).biUnion fun r =>
    (Finset.range (parts.getD r 0)).image fun c => (r, c)

theorem mem_youngBoard {parts : List ℕ} {r c : ℕ} :
    (r, c) ∈ youngBoard parts ↔ r < parts.length ∧ c < parts.getD r 0 := by
  simp only [youngBoard, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨r', hr', c', hc', rfl, rfl⟩
    exact ⟨hr', hc'⟩
  · rintro ⟨hr, hc⟩
    exact ⟨r, hr, c, hc, rfl, rfl⟩

/-- Downward-closed (Young / Ferrers) board property: if `(r, c) ∈ B` then every cell
`(r', c')` with `r' ≤ r` and `c' ≤ c` also lies in `B`. -/
def IsYoungBoard (B : Board) : Prop :=
  ∀ r c r' c', (r, c) ∈ B → r' ≤ r → c' ≤ c → (r', c') ∈ B

theorem isYoungBoard_rectBoard (m n : ℕ) : IsYoungBoard (rectBoard m n) := by
  intro r c r' c' h hr hc
  rw [mem_rectBoard] at h ⊢
  omega

theorem isYoungBoard_youngBoard {parts : List ℕ}
    (hanti : ∀ i j, i ≤ j → j < parts.length → parts.getD j 0 ≤ parts.getD i 0) :
    IsYoungBoard (youngBoard parts) := by
  intro r c r' c' h hr hc
  rw [mem_youngBoard] at h ⊢
  refine ⟨lt_of_le_of_lt hr h.1, ?_⟩
  have hle := hanti r' r hr h.1
  omega

/-- A domino on `ℕ × ℕ`: either horizontal (lying) covering `(r, c)` and `(r, c+1)`,
or vertical (standing) covering `(r, c)` and `(r+1, c)`. -/
inductive Domino : Type
  | horiz (r c : ℕ)
  | vert (r c : ℕ)
  deriving DecidableEq, Repr

namespace Domino

/-- The two unit squares covered by a domino. -/
def cells : Domino → Finset (ℕ × ℕ)
  | horiz r c => {(r, c), (r, c + 1)}
  | vert r c => {(r, c), (r + 1, c)}

theorem card_cells (d : Domino) : d.cells.card = 2 := by
  cases d with
  | horiz r c =>
    rw [cells, Finset.card_pair]
    simp
  | vert r c =>
    rw [cells, Finset.card_pair]
    simp

theorem mem_cells_horiz {r c x y : ℕ} :
    (x, y) ∈ (horiz r c).cells ↔ (x = r ∧ y = c) ∨ (x = r ∧ y = c + 1) := by
  simp [cells]

theorem mem_cells_vert {r c x y : ℕ} :
    (x, y) ∈ (vert r c).cells ↔ (x = r ∧ y = c) ∨ (x = r + 1 ∧ y = c) := by
  simp [cells]

theorem cells_injective : Function.Injective Domino.cells := by
  intro d₁ d₂ h
  cases d₁ with
  | horiz r₁ c₁ =>
    cases d₂ with
    | horiz r₂ c₂ =>
      have h1 : (r₁, c₁) ∈ (horiz r₂ c₂).cells := h ▸ by simp [cells]
      have h2 : (r₁, c₁ + 1) ∈ (horiz r₂ c₂).cells := h ▸ by simp [cells]
      rw [mem_cells_horiz] at h1 h2
      have hr : r₁ = r₂ := by omega
      have hc : c₁ = c₂ := by omega
      subst hr; subst hc; rfl
    | vert r₂ c₂ =>
      have h1 : (r₁, c₁) ∈ (vert r₂ c₂).cells := h ▸ by simp [cells]
      have h2 : (r₁, c₁ + 1) ∈ (vert r₂ c₂).cells := h ▸ by simp [cells]
      rw [mem_cells_vert] at h1 h2
      omega
  | vert r₁ c₁ =>
    cases d₂ with
    | horiz r₂ c₂ =>
      have h1 : (r₁, c₁) ∈ (horiz r₂ c₂).cells := h ▸ by simp [cells]
      have h2 : (r₁ + 1, c₁) ∈ (horiz r₂ c₂).cells := h ▸ by simp [cells]
      rw [mem_cells_horiz] at h1 h2
      omega
    | vert r₂ c₂ =>
      have h1 : (r₁, c₁) ∈ (vert r₂ c₂).cells := h ▸ by simp [cells]
      have h2 : (r₁ + 1, c₁) ∈ (vert r₂ c₂).cells := h ▸ by simp [cells]
      rw [mem_cells_vert] at h1 h2
      have hr : r₁ = r₂ := by omega
      have hc : c₁ = c₂ := by omega
      subst hr; subst hc; rfl

/-- The standing-domino transfer-matrix weight `ψ`: `-(-1)^(r+c) * c` on vertical dominoes,
`0` on horizontal dominoes. Every up-flip adds `+1` to the sum over a tiling. -/
def vertWeight : Domino → ℤ
  | horiz _ _ => 0
  | vert r c => if isBlue r c then -(c : ℤ) else (c : ℤ)

/-- The lying-domino weight `(-1)^(r+c) * r` on horizontal dominoes, `0` on vertical dominoes
(the repository weight in `report.md` Theorem 1(d)). Every up-flip also adds `+1`. -/
def horizWeight : Domino → ℤ
  | horiz r c => if isBlue r c then (r : ℤ) else -(r : ℤ)
  | vert _ _ => 0

/-- Transpose a domino across the diagonal `(r, c) ↦ (c, r)`. -/
def transpose : Domino → Domino
  | horiz r c => vert c r
  | vert r c => horiz c r

theorem transpose_transpose (d : Domino) : d.transpose.transpose = d := by
  cases d <;> rfl

theorem transpose_injective : Function.Injective Domino.transpose :=
  Function.LeftInverse.injective transpose_transpose

theorem cells_transpose (d : Domino) :
    d.transpose.cells = d.cells.image Prod.swap := by
  cases d <;> ext ⟨x, y⟩ <;> simp [transpose, cells]

end Domino

/-- Horizontal and vertical dominoes starting in `B`. Their second cells may lie outside `B`. -/
def allDominoes (B : Board) : Finset Domino :=
  (B.image fun p => Domino.horiz p.1 p.2) ∪ (B.image fun p => Domino.vert p.1 p.2)

theorem mem_allDominoes_of_subset {B : Board} {d : Domino} (h : d.cells ⊆ B) :
    d ∈ allDominoes B := by
  rw [allDominoes, Finset.mem_union]
  cases d with
  | horiz r c =>
    left
    rw [Finset.mem_image]
    exact ⟨(r, c), h (by simp [Domino.cells]), rfl⟩
  | vert r c =>
    right
    rw [Finset.mem_image]
    exact ⟨(r, c), h (by simp [Domino.cells]), rfl⟩

/-- A domino tiling of a finite board `B`: a finite set of pairwise-disjoint dominoes
whose cells partition `B`. -/
structure Tiling (B : Board) : Type where
  doms : Finset Domino
  subset_board : ∀ d ∈ doms, d.cells ⊆ B
  pairwise_disjoint : (doms : Set Domino).PairwiseDisjoint Domino.cells
  biUnion_eq : doms.biUnion Domino.cells = B

namespace Tiling

variable {B : Board}

@[ext]
theorem ext {T₁ T₂ : Tiling B} (h : T₁.doms = T₂.doms) : T₁ = T₂ := by
  cases T₁; cases T₂; simp only [mk.injEq]; exact h

instance : DecidableEq (Tiling B) := fun T₁ T₂ =>
  decidable_of_iff (T₁.doms = T₂.doms) ⟨Tiling.ext, congrArg Tiling.doms⟩

theorem doms_subset_allDominoes (T : Tiling B) : T.doms ⊆ allDominoes B :=
  fun _ hd => mem_allDominoes_of_subset (T.subset_board _ hd)

/-- Every tiling embeds into the finite powerset of `allDominoes B`. -/
noncomputable instance instFintype (B : Board) : Fintype (Tiling B) :=
  Fintype.ofInjective
    (fun T : Tiling B => (⟨T.doms, Finset.mem_powerset.mpr T.doms_subset_allDominoes⟩ :
      {S : Finset Domino // S ∈ (allDominoes B).powerset}))
    (fun _ _ h => Tiling.ext (congrArg Subtype.val h))

/-- Every square in `B` is covered by a unique domino in `T`. -/
theorem exists_unique_cover (T : Tiling B) {p : ℕ × ℕ} (hp : p ∈ B) :
    ∃! d, d ∈ T.doms ∧ p ∈ d.cells := by
  rw [← T.biUnion_eq, Finset.mem_biUnion] at hp
  rcases hp with ⟨d, hd, hpd⟩
  refine ⟨d, ⟨hd, hpd⟩, ?_⟩
  rintro d' ⟨hd', hpd'⟩
  by_contra hne
  have hdisj := T.pairwise_disjoint hd' hd hne
  exact Finset.disjoint_left.mp hdisj hpd' hpd

theorem eq_of_mem_cells (T : Tiling B) {d₁ d₂ : Domino} {p : ℕ × ℕ}
    (h₁ : d₁ ∈ T.doms) (h₂ : d₂ ∈ T.doms) (hp₁ : p ∈ d₁.cells) (hp₂ : p ∈ d₂.cells) :
    d₁ = d₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (T.pairwise_disjoint h₁ h₂ hne) hp₁ hp₂

theorem card_doms_mul_two (T : Tiling B) : 2 * T.doms.card = B.card := by
  conv_rhs => rw [← T.biUnion_eq]
  rw [Finset.card_biUnion T.pairwise_disjoint]
  have h : ∑ d ∈ T.doms, d.cells.card = ∑ _d ∈ T.doms, 2 :=
    Finset.sum_congr rfl fun d _ => d.card_cells
  rw [h, Finset.sum_const, smul_eq_mul, mul_comm]

theorem even_card_of_tiling (T : Tiling B) : Even B.card :=
  ⟨T.doms.card, by have := T.card_doms_mul_two; omega⟩

/-- The `ψ` score of a tiling: sum of `vertWeight` over all dominoes. -/
def psi (T : Tiling B) : ℤ := ∑ d ∈ T.doms, d.vertWeight

/-- The horizontal-domino weight of a tiling (used in Phase 4 Theorem 1(d)). -/
def totalHorizWeight (T : Tiling B) : ℤ := ∑ d ∈ T.doms, d.horizWeight

end Tiling

/-- Any rectangle with odd area admits no domino tiling. -/
theorem rectBoard_odd_isEmpty {m n : ℕ} (hodd : Odd (m * n)) :
    IsEmpty (Tiling (rectBoard m n)) := by
  refine ⟨fun T => ?_⟩
  have hev : Even (m * n) := by
    rw [← card_rectBoard m n]
    exact T.even_card_of_tiling
  exact (Nat.not_even_iff_odd.mpr hodd) hev

theorem rectBoard_3_odd_isEmpty (k : ℕ) : IsEmpty (Tiling (rectBoard 3 (2 * k + 1))) :=
  rectBoard_odd_isEmpty ⟨3 * k + 1, by ring⟩

/-! ## `2 × 2` Blocks and Chessboard-Oriented Flips -/

/-- The `2 × 2` square of cells with lower-left corner `(r, c)`. -/
def block2x2 (r c : ℕ) : Finset (ℕ × ℕ) :=
  {(r, c), (r, c + 1), (r + 1, c), (r + 1, c + 1)}

/-- The pair of horizontal dominoes filling `block2x2 r c`. -/
def hPair (r c : ℕ) : Finset Domino :=
  {Domino.horiz r c, Domino.horiz (r + 1) c}

/-- The pair of vertical dominoes filling `block2x2 r c`. -/
def vPair (r c : ℕ) : Finset Domino :=
  {Domino.vert r c, Domino.vert r (c + 1)}

theorem hPair_biUnion_cells (r c : ℕ) : (hPair r c).biUnion Domino.cells = block2x2 r c := by
  ext ⟨x, y⟩
  simp only [hPair, block2x2, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨d, rfl | rfl, hp⟩
    · rw [Domino.mem_cells_horiz] at hp; tauto
    · rw [Domino.mem_cells_horiz] at hp; tauto
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩) <;> rw [hx, hy]
    · exact ⟨Domino.horiz r c, Or.inl rfl, by simp [Domino.cells]⟩
    · exact ⟨Domino.horiz r c, Or.inl rfl, by simp [Domino.cells]⟩
    · exact ⟨Domino.horiz (r + 1) c, Or.inr rfl, by simp [Domino.cells]⟩
    · exact ⟨Domino.horiz (r + 1) c, Or.inr rfl, by simp [Domino.cells]⟩

theorem vPair_biUnion_cells (r c : ℕ) : (vPair r c).biUnion Domino.cells = block2x2 r c := by
  ext ⟨x, y⟩
  simp only [vPair, block2x2, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨d, rfl | rfl, hp⟩
    · rw [Domino.mem_cells_vert] at hp; tauto
    · rw [Domino.mem_cells_vert] at hp; tauto
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩) <;> rw [hx, hy]
    · exact ⟨Domino.vert r c, Or.inl rfl, by simp [Domino.cells]⟩
    · exact ⟨Domino.vert r (c + 1), Or.inr rfl, by simp [Domino.cells]⟩
    · exact ⟨Domino.vert r c, Or.inl rfl, by simp [Domino.cells]⟩
    · exact ⟨Domino.vert r (c + 1), Or.inr rfl, by simp [Domino.cells]⟩

theorem hPair_disjoint_vPair (r c : ℕ) : Disjoint (hPair r c) (vPair r c) := by
  rw [Finset.disjoint_left]
  intro d hd1 hd2
  simp [hPair, vPair] at hd1 hd2
  rcases hd1 with rfl | rfl <;> rcases hd2 with h | h <;> cases h

theorem hPair_pairwise_disjoint (r c : ℕ) :
    ((hPair r c : Finset Domino) : Set Domino).PairwiseDisjoint Domino.cells := by
  intro d₁ hd₁ d₂ hd₂ hne
  simp only [Finset.mem_coe, hPair, Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
  rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
  · exact absurd rfl hne
  · simp only [Function.onFun, Finset.disjoint_left]
    intro ⟨x, y⟩ hp1 hp2
    simp only [Domino.cells, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp1 hp2
    omega
  · simp only [Function.onFun, Finset.disjoint_left]
    intro ⟨x, y⟩ hp1 hp2
    simp only [Domino.cells, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp1 hp2
    omega
  · exact absurd rfl hne

theorem vPair_pairwise_disjoint (r c : ℕ) :
    ((vPair r c : Finset Domino) : Set Domino).PairwiseDisjoint Domino.cells := by
  intro d₁ hd₁ d₂ hd₂ hne
  simp only [Finset.mem_coe, vPair, Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
  rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
  · exact absurd rfl hne
  · simp only [Function.onFun, Finset.disjoint_left]
    intro ⟨x, y⟩ hp1 hp2
    simp only [Domino.cells, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp1 hp2
    omega
  · simp only [Function.onFun, Finset.disjoint_left]
    intro ⟨x, y⟩ hp1 hp2
    simp only [Domino.cells, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp1 hp2
    omega
  · exact absurd rfl hne

theorem sum_vertWeight_hPair (r c : ℕ) : ∑ d ∈ hPair r c, d.vertWeight = 0 := by
  rw [hPair, Finset.sum_pair (by simp)]
  simp [Domino.vertWeight]

theorem sum_vertWeight_vPair (r c : ℕ) :
    ∑ d ∈ vPair r c, d.vertWeight = if isBlue r c then 1 else -1 := by
  rw [vPair, Finset.sum_pair (by simp)]
  simp only [Domino.vertWeight, isBlue_succ_right]
  cases isBlue r c <;> simp

theorem sum_horizWeight_vPair (r c : ℕ) : ∑ d ∈ vPair r c, d.horizWeight = 0 := by
  rw [vPair, Finset.sum_pair (by simp)]
  simp [Domino.horizWeight]

theorem sum_horizWeight_hPair (r c : ℕ) :
    ∑ d ∈ hPair r c, d.horizWeight = if isBlue r c then -1 else 1 := by
  rw [hPair, Finset.sum_pair (by simp)]
  simp only [Domino.horizWeight, isBlue_succ_left]
  cases isBlue r c <;> simp

/-- Helper: replacing a subset `P ⊆ T.doms` by another pairwise-disjoint set `Q` covering the
exact same cells produces a valid tiling of `B`. -/
def Tiling.replaceBlock {B : Board} (T : Tiling B) (P Q : Finset Domino)
    (hP : P ⊆ T.doms)
    (hQdisj : (Q : Set Domino).PairwiseDisjoint Domino.cells)
    (hcells : Q.biUnion Domino.cells = P.biUnion Domino.cells) : Tiling B where
  doms := (T.doms \ P) ∪ Q
  subset_board := by
    intro d hd
    rw [Finset.mem_union] at hd
    rcases hd with hd | hd
    · exact T.subset_board d (Finset.mem_sdiff.mp hd).1
    · intro p hp
      have hp' : p ∈ Q.biUnion Domino.cells := Finset.mem_biUnion.mpr ⟨d, hd, hp⟩
      rw [hcells, Finset.mem_biUnion] at hp'
      rcases hp' with ⟨d', hd', hpd'⟩
      exact T.subset_board d' (hP hd') hpd'
  pairwise_disjoint := by
    intro d₁ hd₁ d₂ hd₂ hne
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff] at hd₁ hd₂
    rcases hd₁ with ⟨hd₁T, hd₁P⟩ | hd₁Q <;> rcases hd₂ with ⟨hd₂T, hd₂P⟩ | hd₂Q
    · exact T.pairwise_disjoint hd₁T hd₂T hne
    · simp only [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      have hpP : p ∈ P.biUnion Domino.cells := hcells ▸ Finset.mem_biUnion.mpr ⟨d₂, hd₂Q, hp₂⟩
      rcases Finset.mem_biUnion.mp hpP with ⟨d', hd'P, hpd'⟩
      have heq : d₁ = d' := T.eq_of_mem_cells hd₁T (hP hd'P) hp₁ hpd'
      exact hd₁P (heq ▸ hd'P)
    · simp only [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      have hpP : p ∈ P.biUnion Domino.cells := hcells ▸ Finset.mem_biUnion.mpr ⟨d₁, hd₁Q, hp₁⟩
      rcases Finset.mem_biUnion.mp hpP with ⟨d', hd'P, hpd'⟩
      have heq : d₂ = d' := T.eq_of_mem_cells hd₂T (hP hd'P) hp₂ hpd'
      exact hd₂P (heq ▸ hd'P)
    · exact hQdisj hd₁Q hd₂Q hne
  biUnion_eq := by
    rw [Finset.union_biUnion, hcells, ← Finset.union_biUnion, Finset.sdiff_union_of_subset hP,
      T.biUnion_eq]

/-- Flip horizontal pair to vertical pair at `(r, c)`. -/
def Tiling.flipHtoV {B : Board} (T : Tiling B) (r c : ℕ) (h : hPair r c ⊆ T.doms) : Tiling B :=
  T.replaceBlock (hPair r c) (vPair r c) h (vPair_pairwise_disjoint r c)
    (by rw [vPair_biUnion_cells, hPair_biUnion_cells])

/-- Flip vertical pair to horizontal pair at `(r, c)`. -/
def Tiling.flipVtoH {B : Board} (T : Tiling B) (r c : ℕ) (h : vPair r c ⊆ T.doms) : Tiling B :=
  T.replaceBlock (vPair r c) (hPair r c) h (hPair_pairwise_disjoint r c)
    (by rw [hPair_biUnion_cells, vPair_biUnion_cells])

/-- An oriented up-flip at the `2 × 2` block with lower-left corner `(r, c)`:
- if `(r, c)` is blue, two horizontal dominoes turn into two vertical ones;
- if `(r, c)` is white, two vertical dominoes turn into two horizontal ones. -/
def UpFlipAt (B : Board) (r c : ℕ) (T₁ T₂ : Tiling B) : Prop :=
  if isBlue r c then
    hPair r c ⊆ T₁.doms ∧ T₂.doms = (T₁.doms \ hPair r c) ∪ vPair r c
  else
    vPair r c ⊆ T₁.doms ∧ T₂.doms = (T₁.doms \ vPair r c) ∪ hPair r c

/-- `UpFlip B T₁ T₂` holds when `T₂` is reached from `T₁` by a single upward `2 × 2` flip. -/
def UpFlip (B : Board) (T₁ T₂ : Tiling B) : Prop :=
  ∃ r c, UpFlipAt B r c T₁ T₂

/-- Undirected `2 × 2` flip relation. -/
def Flip (B : Board) (T₁ T₂ : Tiling B) : Prop :=
  UpFlip B T₁ T₂ ∨ UpFlip B T₂ T₁

/-- A directed path of `n` consecutive up-flips from `T₁` to `T₂`. -/
inductive UpFlipPath (B : Board) : ℕ → Tiling B → Tiling B → Prop
  | refl (T : Tiling B) : UpFlipPath B 0 T T
  | step {n : ℕ} {T₁ T₂ T₃ : Tiling B} :
      UpFlip B T₁ T₂ → UpFlipPath B n T₂ T₃ → UpFlipPath B (n + 1) T₁ T₃

/-- A minimal tiling has no incoming up-flip. -/
def IsMinimalTiling (B : Board) (T : Tiling B) : Prop :=
  ∀ T' : Tiling B, ¬ UpFlip B T' T

theorem UpFlipPath.trans {B : Board} {m n : ℕ} {T₁ T₂ T₃ : Tiling B}
    (h₁ : UpFlipPath B m T₁ T₂) (h₂ : UpFlipPath B n T₂ T₃) :
    UpFlipPath B (m + n) T₁ T₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | @step k A C D hAC _ ih =>
    have := UpFlipPath.step hAC (ih h₂)
    rwa [Nat.succ_add]

theorem UpFlipPath.snoc {B : Board} {n : ℕ} {T₁ T₂ T₃ : Tiling B}
    (h₁ : UpFlipPath B n T₁ T₂) (h₂ : UpFlip B T₂ T₃) :
    UpFlipPath B (n + 1) T₁ T₃ :=
  h₁.trans (UpFlipPath.step h₂ (UpFlipPath.refl T₃))

theorem disjoint_sdiff_vPair {B : Board} (T : Tiling B) {r c : ℕ} (h : hPair r c ⊆ T.doms) :
    Disjoint (T.doms \ hPair r c) (vPair r c) := by
  rw [Finset.disjoint_left]
  intro d hd1 hd2
  have hdT : d ∈ T.doms := (Finset.mem_sdiff.mp hd1).1
  have hdnotH : d ∉ hPair r c := (Finset.mem_sdiff.mp hd1).2
  have hmem0 : Domino.horiz r c ∈ hPair r c := by simp [hPair]
  simp only [vPair, Finset.mem_insert, Finset.mem_singleton] at hd2
  rcases hd2 with rfl | rfl
  · have heq := T.eq_of_mem_cells hdT (h hmem0)
      (by simp [Domino.cells] : (r, c) ∈ (Domino.vert r c).cells)
      (by simp [Domino.cells] : (r, c) ∈ (Domino.horiz r c).cells)
    exact hdnotH (heq ▸ hmem0)
  · have heq := T.eq_of_mem_cells hdT (h hmem0)
      (by simp [Domino.cells] : (r, c + 1) ∈ (Domino.vert r (c + 1)).cells)
      (by simp [Domino.cells] : (r, c + 1) ∈ (Domino.horiz r c).cells)
    exact hdnotH (heq ▸ hmem0)

theorem disjoint_sdiff_hPair {B : Board} (T : Tiling B) {r c : ℕ} (h : vPair r c ⊆ T.doms) :
    Disjoint (T.doms \ vPair r c) (hPair r c) := by
  rw [Finset.disjoint_left]
  intro d hd1 hd2
  have hdT : d ∈ T.doms := (Finset.mem_sdiff.mp hd1).1
  have hdnotV : d ∉ vPair r c := (Finset.mem_sdiff.mp hd1).2
  have hmem0 : Domino.vert r c ∈ vPair r c := by simp [vPair]
  simp only [hPair, Finset.mem_insert, Finset.mem_singleton] at hd2
  rcases hd2 with rfl | rfl
  · have heq := T.eq_of_mem_cells hdT (h hmem0)
      (by simp [Domino.cells] : (r, c) ∈ (Domino.horiz r c).cells)
      (by simp [Domino.cells] : (r, c) ∈ (Domino.vert r c).cells)
    exact hdnotV (heq ▸ hmem0)
  · have heq := T.eq_of_mem_cells hdT (h hmem0)
      (by simp [Domino.cells] : (r + 1, c) ∈ (Domino.horiz (r + 1) c).cells)
      (by simp [Domino.cells] : (r + 1, c) ∈ (Domino.vert r c).cells)
    exact hdnotV (heq ▸ hmem0)

/-- Universal grading theorem: EVERY upward flip on ANY board increases `psi` by exactly `+1`. -/
theorem upFlip_psi {B : Board} {T₁ T₂ : Tiling B} (h : UpFlip B T₁ T₂) :
    T₂.psi = T₁.psi + 1 := by
  rcases h with ⟨r, c, hrc⟩
  unfold UpFlipAt at hrc
  cases hb : isBlue r c with
  | true =>
    simp only [hb, ite_true] at hrc
    rcases hrc with ⟨hsub, hdom⟩
    have hdisj := disjoint_sdiff_vPair T₁ hsub
    have hsum1 : T₁.psi = (∑ d ∈ T₁.doms \ hPair r c, d.vertWeight) +
        ∑ d ∈ hPair r c, d.vertWeight := by
      unfold Tiling.psi
      rw [Finset.sum_sdiff hsub]
    have hsum2 : T₂.psi = (∑ d ∈ T₁.doms \ hPair r c, d.vertWeight) +
        ∑ d ∈ vPair r c, d.vertWeight := by
      unfold Tiling.psi
      rw [hdom, Finset.sum_union hdisj]
    rw [sum_vertWeight_hPair] at hsum1
    rw [sum_vertWeight_vPair, hb] at hsum2
    simp only [↓reduceIte] at hsum2
    omega
  | false =>
    simp only [hb, Bool.false_eq_true, ite_false] at hrc
    rcases hrc with ⟨hsub, hdom⟩
    have hdisj := disjoint_sdiff_hPair T₁ hsub
    have hsum1 : T₁.psi = (∑ d ∈ T₁.doms \ vPair r c, d.vertWeight) +
        ∑ d ∈ vPair r c, d.vertWeight := by
      unfold Tiling.psi
      rw [Finset.sum_sdiff hsub]
    have hsum2 : T₂.psi = (∑ d ∈ T₁.doms \ vPair r c, d.vertWeight) +
        ∑ d ∈ hPair r c, d.vertWeight := by
      unfold Tiling.psi
      rw [hdom, Finset.sum_union hdisj]
    rw [sum_vertWeight_vPair, hb] at hsum1
    simp only [Bool.false_eq_true, ↓reduceIte] at hsum1
    rw [sum_vertWeight_hPair] at hsum2
    omega

/-- Universal grading theorem for `totalHorizWeight`: every up-flip also adds `+1`. -/
theorem upFlip_totalHorizWeight {B : Board} {T₁ T₂ : Tiling B} (h : UpFlip B T₁ T₂) :
    T₂.totalHorizWeight = T₁.totalHorizWeight + 1 := by
  rcases h with ⟨r, c, hrc⟩
  unfold UpFlipAt at hrc
  cases hb : isBlue r c with
  | true =>
    simp only [hb, ite_true] at hrc
    rcases hrc with ⟨hsub, hdom⟩
    have hdisj := disjoint_sdiff_vPair T₁ hsub
    have hsum1 : T₁.totalHorizWeight = (∑ d ∈ T₁.doms \ hPair r c, d.horizWeight) +
        ∑ d ∈ hPair r c, d.horizWeight := by
      unfold Tiling.totalHorizWeight
      rw [Finset.sum_sdiff hsub]
    have hsum2 : T₂.totalHorizWeight = (∑ d ∈ T₁.doms \ hPair r c, d.horizWeight) +
        ∑ d ∈ vPair r c, d.horizWeight := by
      unfold Tiling.totalHorizWeight
      rw [hdom, Finset.sum_union hdisj]
    rw [sum_horizWeight_hPair, hb] at hsum1
    simp only [↓reduceIte] at hsum1
    rw [sum_horizWeight_vPair] at hsum2
    omega
  | false =>
    simp only [hb, Bool.false_eq_true, ite_false] at hrc
    rcases hrc with ⟨hsub, hdom⟩
    have hdisj := disjoint_sdiff_hPair T₁ hsub
    have hsum1 : T₁.totalHorizWeight = (∑ d ∈ T₁.doms \ vPair r c, d.horizWeight) +
        ∑ d ∈ vPair r c, d.horizWeight := by
      unfold Tiling.totalHorizWeight
      rw [Finset.sum_sdiff hsub]
    have hsum2 : T₂.totalHorizWeight = (∑ d ∈ T₁.doms \ vPair r c, d.horizWeight) +
        ∑ d ∈ hPair r c, d.horizWeight := by
      unfold Tiling.totalHorizWeight
      rw [hdom, Finset.sum_union hdisj]
    rw [sum_horizWeight_vPair] at hsum1
    rw [sum_horizWeight_hPair, hb] at hsum2
    simp only [Bool.false_eq_true, ↓reduceIte] at hsum2
    omega

theorem upFlipPath_psi {B : Board} {n : ℕ} {T₁ T₂ : Tiling B} (h : UpFlipPath B n T₁ T₂) :
    T₂.psi = T₁.psi + (n : ℤ) := by
  induction h with
  | refl => simp
  | step hstep _ ih =>
    have h1 := upFlip_psi hstep
    omega

theorem upFlipPath_totalHorizWeight {B : Board} {n : ℕ} {T₁ T₂ : Tiling B}
    (h : UpFlipPath B n T₁ T₂) :
    T₂.totalHorizWeight = T₁.totalHorizWeight + (n : ℤ) := by
  induction h with
  | refl => simp
  | step hstep _ ih =>
    have h1 := upFlip_totalHorizWeight hstep
    omega

/-- Every directed path of up-flips between two tilings has the exact same length. -/
theorem upFlipPath_length_unique {B : Board} {m n : ℕ} {T₁ T₂ : Tiling B}
    (hm : UpFlipPath B m T₁ T₂) (hn : UpFlipPath B n T₁ T₂) : m = n := by
  have h1 := upFlipPath_psi hm
  have h2 := upFlipPath_psi hn
  omega

/-- The up-flip digraph is acyclic on every finite board. -/
theorem upFlipPath_acyclic {B : Board} {n : ℕ} {T : Tiling B}
    (h : UpFlipPath B n T T) : n = 0 :=
  upFlipPath_length_unique h (UpFlipPath.refl T)

/-- If every tiling other than `T₀` admits a down-flip, then `T₀` is the unique minimal tiling
and every tiling `T` is reachable from `T₀` by a unique number of up-flips, equal to
`(T.psi - T₀.psi).toNat`. -/
theorem reachable_of_unique_minimal {B : Board} (T₀ : Tiling B)
    (hdown : ∀ T : Tiling B, T ≠ T₀ → ∃ T' : Tiling B, UpFlip B T' T) :
    IsMinimalTiling B T₀ ∧
    (∀ T : Tiling B, IsMinimalTiling B T ↔ T = T₀) ∧
    (∀ T : Tiling B, ∃! n : ℕ, UpFlipPath B n T₀ T) ∧
    (∀ T : Tiling B, UpFlipPath B (T.psi - T₀.psi).toNat T₀ T ∧ T₀.psi ≤ T.psi) := by
  have hmin : ∃ M : ℤ, ∀ T : Tiling B, M ≤ T.psi := by
    let S : Finset ℤ := (Finset.univ : Finset (Tiling B)).image Tiling.psi
    have hne : S.Nonempty := ⟨T₀.psi, Finset.mem_image.mpr ⟨T₀, Finset.mem_univ _, rfl⟩⟩
    refine ⟨S.min' hne, fun T => Finset.min'_le S _ ?_⟩
    exact Finset.mem_image.mpr ⟨T, Finset.mem_univ _, rfl⟩
  rcases hmin with ⟨M, hM⟩
  have hreach : ∀ k : ℕ, ∀ T : Tiling B, (T.psi - M).toNat ≤ k →
      ∃ n : ℕ, UpFlipPath B n T₀ T := by
    intro k
    induction k with
    | zero =>
      intro T hk
      by_cases hT : T = T₀
      · exact ⟨0, hT ▸ UpFlipPath.refl T₀⟩
      · rcases hdown T hT with ⟨T', hstep⟩
        have hpsi := upFlip_psi hstep
        have hMT' := hM T'
        omega
    | succ k ih =>
      intro T hk
      by_cases hT : T = T₀
      · exact ⟨0, hT ▸ UpFlipPath.refl T₀⟩
      · rcases hdown T hT with ⟨T', hstep⟩
        have hpsi := upFlip_psi hstep
        have hMT' := hM T'
        have hk' : (T'.psi - M).toNat ≤ k := by omega
        rcases ih T' hk' with ⟨n, hn⟩
        exact ⟨n + 1, hn.snoc hstep⟩
  have hall : ∀ T : Tiling B, ∃ n : ℕ, UpFlipPath B n T₀ T :=
    fun T => hreach (T.psi - M).toNat T le_rfl
  have hT₀_min : IsMinimalTiling B T₀ := by
    intro T' hstep
    rcases hall T' with ⟨n, hn⟩
    have hpsi1 := upFlipPath_psi hn
    have hpsi2 := upFlip_psi hstep
    omega
  refine ⟨hT₀_min, ?_, ?_, ?_⟩
  · intro T
    constructor
    · intro hminT
      by_contra hne
      rcases hdown T hne with ⟨T', hstep⟩
      exact hminT T' hstep
    · rintro rfl; exact hT₀_min
  · intro T
    rcases hall T with ⟨n, hn⟩
    exact ⟨n, hn, fun m hm => upFlipPath_length_unique hm hn⟩
  · intro T
    rcases hall T with ⟨n, hn⟩
    have hpsi := upFlipPath_psi hn
    have hle : T₀.psi ≤ T.psi := by omega
    have htoNat : (T.psi - T₀.psi).toNat = n := by omega
    exact ⟨htoNat ▸ hn, hle⟩

/-! ## Transpose Symmetry for Rectangles -/

/-- Transposing a tiling of `m × n` gives a tiling of `n × m`. -/
def Tiling.transpose {m n : ℕ} (T : Tiling (rectBoard m n)) : Tiling (rectBoard n m) where
  doms := T.doms.image Domino.transpose
  subset_board := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨d₀, hd₀, rfl⟩
    intro p hp
    rw [Domino.cells_transpose, Finset.mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hqB := T.subset_board d₀ hd₀ hq
    rw [mem_rectBoard] at hqB ⊢
    exact ⟨hqB.2, hqB.1⟩
  pairwise_disjoint := by
    intro d₁ hd₁ d₂ hd₂ hne
    simp only [Finset.mem_coe, Finset.mem_image] at hd₁ hd₂
    rcases hd₁ with ⟨a₁, ha₁, rfl⟩
    rcases hd₂ with ⟨a₂, ha₂, rfl⟩
    have hnea : a₁ ≠ a₂ := fun h => hne (congrArg Domino.transpose h)
    simp only [Function.onFun, Domino.cells_transpose, Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨q₂, hq₂, hsw⟩
    have hqeq : q₁ = q₂ := Prod.swap_injective hsw.symm
    exact Finset.disjoint_left.mp (T.pairwise_disjoint ha₁ ha₂ hnea) hq₁ (hqeq ▸ hq₂)
  biUnion_eq := by
    ext ⟨r, c⟩
    simp only [Finset.mem_biUnion, Finset.mem_image, mem_rectBoard]
    constructor
    · rintro ⟨_, ⟨d₀, hd₀, rfl⟩, hp⟩
      rw [Domino.cells_transpose, Finset.mem_image] at hp
      rcases hp with ⟨⟨r₀, c₀⟩, hq, hsw⟩
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hsw
      rcases hsw with ⟨rfl, rfl⟩
      have hB := T.subset_board d₀ hd₀ hq
      rw [mem_rectBoard] at hB
      exact ⟨hB.2, hB.1⟩
    · rintro ⟨hr, hc⟩
      have hmem : (c, r) ∈ rectBoard m n := mem_rectBoard.mpr ⟨hc, hr⟩
      rcases T.exists_unique_cover hmem with ⟨d₀, ⟨hd₀, hpd₀⟩, _⟩
      refine ⟨d₀.transpose, ⟨d₀, hd₀, rfl⟩, ?_⟩
      rw [Domino.cells_transpose, Finset.mem_image]
      exact ⟨(c, r), hpd₀, rfl⟩

theorem Tiling.transpose_transpose {m n : ℕ} (T : Tiling (rectBoard m n)) :
    T.transpose.transpose = T := by
  ext d
  change d ∈ (T.doms.image Domino.transpose).image Domino.transpose ↔ d ∈ T.doms
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    simpa [Domino.transpose_transpose] using ha
  · intro hd
    exact ⟨d.transpose, ⟨d, hd, rfl⟩, d.transpose_transpose⟩

/-- Bijection between tilings of `m × n` and `n × m`. -/
def transposeEquiv (m n : ℕ) : Tiling (rectBoard m n) ≃ Tiling (rectBoard n m) where
  toFun := Tiling.transpose
  invFun := Tiling.transpose
  left_inv := Tiling.transpose_transpose
  right_inv := Tiling.transpose_transpose

theorem hPair_image_transpose (r c : ℕ) :
    (hPair r c).image Domino.transpose = vPair c r := by
  ext d
  simp only [hPair, vPair, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl | rfl, rfl⟩ <;> simp [Domino.transpose]
  · rintro (rfl | rfl)
    · exact ⟨Domino.horiz r c, Or.inl rfl, rfl⟩
    · exact ⟨Domino.horiz (r + 1) c, Or.inr rfl, rfl⟩

theorem vPair_image_transpose (r c : ℕ) :
    (vPair r c).image Domino.transpose = hPair c r := by
  ext d
  simp only [hPair, vPair, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl | rfl, rfl⟩ <;> simp [Domino.transpose]
  · rintro (rfl | rfl)
    · exact ⟨Domino.vert r c, Or.inl rfl, rfl⟩
    · exact ⟨Domino.vert r (c + 1), Or.inr rfl, rfl⟩

/-- Transposing a rectangle swaps horizontal and vertical dominoes while preserving chessboard
colours, hence reverses every up-flip. -/
theorem upFlip_transpose_iff {m n : ℕ} {T₁ T₂ : Tiling (rectBoard m n)} :
    UpFlip (rectBoard n m) T₂.transpose T₁.transpose ↔ UpFlip (rectBoard m n) T₁ T₂ := by
  suffices hfwd : ∀ {a b : ℕ} {A C : Tiling (rectBoard a b)},
      UpFlip (rectBoard a b) A C → UpFlip (rectBoard b a) C.transpose A.transpose by
    refine ⟨fun h => ?_, hfwd⟩
    have h' := hfwd h
    rwa [Tiling.transpose_transpose, Tiling.transpose_transpose] at h'
  intro a b A C h
  rcases h with ⟨r, c, hrc⟩
  refine ⟨c, r, ?_⟩
  unfold UpFlipAt at hrc ⊢
  rw [isBlue_swap]
  cases hb : isBlue r c with
  | true =>
    simp only [hb, ite_true] at hrc ⊢
    rcases hrc with ⟨hsub, hdom⟩
    have hdisj := disjoint_sdiff_vPair A hsub
    have hsubC : vPair r c ⊆ C.doms := by
      rw [hdom]
      exact Finset.subset_union_right
    have hback : A.doms = (C.doms \ vPair r c) ∪ hPair r c := by
      rw [hdom, Finset.union_sdiff_cancel_right hdisj, Finset.sdiff_union_of_subset hsub]
    constructor
    · rw [← vPair_image_transpose]
      exact Finset.image_subset_image hsubC
    · change A.doms.image Domino.transpose =
        (C.doms.image Domino.transpose \ hPair c r) ∪ vPair c r
      rw [hback, Finset.image_union, hPair_image_transpose, ← vPair_image_transpose,
        Finset.image_sdiff C.doms (vPair r c) Domino.transpose_injective]
  | false =>
    simp only [hb, Bool.false_eq_true, ite_false] at hrc ⊢
    rcases hrc with ⟨hsub, hdom⟩
    have hdisj := disjoint_sdiff_hPair A hsub
    have hsubC : hPair r c ⊆ C.doms := by
      rw [hdom]
      exact Finset.subset_union_right
    have hback : A.doms = (C.doms \ hPair r c) ∪ vPair r c := by
      rw [hdom, Finset.union_sdiff_cancel_right hdisj, Finset.sdiff_union_of_subset hsub]
    constructor
    · rw [← hPair_image_transpose]
      exact Finset.image_subset_image hsubC
    · change A.doms.image Domino.transpose =
        (C.doms.image Domino.transpose \ vPair c r) ∪ hPair c r
      rw [hback, Finset.image_union, vPair_image_transpose, ← hPair_image_transpose,
        Finset.image_sdiff C.doms (hPair r c) Domino.transpose_injective]

theorem upFlipPath_transpose_iff {m n k : ℕ} {T₁ T₂ : Tiling (rectBoard m n)} :
    UpFlipPath (rectBoard n m) k T₂.transpose T₁.transpose ↔ UpFlipPath (rectBoard m n) k T₁ T₂ := by
  suffices hfwd : ∀ {a b j : ℕ} {A C : Tiling (rectBoard a b)},
      UpFlipPath (rectBoard a b) j A C → UpFlipPath (rectBoard b a) j C.transpose A.transpose by
    refine ⟨fun h => ?_, hfwd⟩
    have h' := hfwd h
    rwa [Tiling.transpose_transpose, Tiling.transpose_transpose] at h'
  intro a b j A C h
  induction h with
  | refl => exact UpFlipPath.refl _
  | step hstep _ ih =>
    exact ih.snoc (upFlip_transpose_iff.mpr hstep)

/-! ## Sequence Predicates: Unimodality, Symmetry, Log-Concavity -/

/-- A list of nonnegative integers is **unimodal** if it rises up to some peak index `m`
and then never rises again (flat tops allowed). -/
def IsUnimodal (l : List ℕ) : Prop :=
  ∃ m : ℕ,
    (∀ i j (hj : j < l.length) (hij : i ≤ j), j ≤ m → l[i]'(lt_of_le_of_lt hij hj) ≤ l[j]) ∧
    (∀ i j (hj : j < l.length) (hij : i ≤ j), m ≤ i → l[j] ≤ l[i]'(lt_of_le_of_lt hij hj))

/-- A list is unimodal iff it contains no dip `l[i] > l[j] < l[k]` with `i < j < k`. -/
theorem isUnimodal_iff_no_dip (l : List ℕ) :
    IsUnimodal l ↔
      ¬ ∃ (i j k : ℕ) (hk : k < l.length) (hij : i < j) (hjk : j < k),
        l[j]'(lt_trans hjk hk) < l[i]'(lt_trans hij (lt_trans hjk hk)) ∧
        l[j]'(lt_trans hjk hk) < l[k] := by
  constructor
  · rintro ⟨m, hup, hdn⟩ ⟨i, j, k, hk, hij, hjk, hji, hjk'⟩
    by_cases hjm : j ≤ m
    · have hle := hup i j (lt_trans hjk hk) (le_of_lt hij) hjm
      omega
    · have hle := hdn j k hk (le_of_lt hjk) (by omega)
      omega
  · intro hnodip
    by_cases hnil : l = []
    · subst hnil
      exact ⟨0, fun _ _ hj => by simp at hj, fun _ _ hj => by simp at hj⟩
    · have hpos : 0 < l.length := List.length_pos_of_ne_nil hnil
      let S : Finset (Fin l.length) := Finset.univ
      have hne : S.Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
      obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image S (fun idx : Fin l.length => l[idx.val]) hne
      refine ⟨m.val, ?_, ?_⟩
      · intro i j hj hij hjm
        by_contra hgt
        push Not at hgt
        have hlt_ij : i < j := lt_of_le_of_ne hij (by rintro rfl; omega)
        have hi_le_m : l[i]'(lt_trans hlt_ij hj) ≤ l[m.val] :=
          hm_max ⟨i, lt_trans hlt_ij hj⟩ (Finset.mem_univ _)
        have hlt_jm : j < m.val := by
          rcases lt_or_eq_of_le hjm with h | rfl
          · exact h
          · omega
        have hjm_lt : l[j] < l[m.val] := by omega
        exact hnodip ⟨i, j, m.val, m.isLt, hlt_ij, hlt_jm, hgt, hjm_lt⟩
      · intro i j hj hij hmi
        by_contra hgt
        push Not at hgt
        have hlt_ij : i < j := lt_of_le_of_ne hij (by rintro rfl; omega)
        have hj_le_m : l[j] ≤ l[m.val] :=
          hm_max ⟨j, hj⟩ (Finset.mem_univ _)
        have hlt_mi : m.val < i := by
          rcases lt_or_eq_of_le hmi with h | rfl
          · exact h
          · omega
        have him_lt : l[i]'(lt_of_le_of_lt hij hj) < l[m.val] := by omega
        exact hnodip ⟨m.val, i, j, hj, hlt_mi, hlt_ij, him_lt, hgt⟩

/-- A list is symmetric if it reads the same backwards. -/
def IsSymmetric (l : List ℕ) : Prop :=
  l.reverse = l

/-- A list is log-concave if `l[i] * l[i+2] ≤ l[i+1]^2` for all consecutive triples. -/
def IsLogConcave (l : List ℕ) : Prop :=
  ∀ i (hi : i + 2 < l.length), l[i] * l[i + 2] ≤ l[i + 1] * l[i + 1]

theorem isUnimodal_reverse {l : List ℕ} (h : IsUnimodal l) : IsUnimodal l.reverse := by
  rw [isUnimodal_iff_no_dip] at h ⊢
  rintro ⟨i, j, k, hk, hij, hjk, h1, h2⟩
  rw [List.length_reverse] at hk
  simp only [List.getElem_reverse] at h1 h2
  refine h ⟨l.length - 1 - k, l.length - 1 - j, l.length - 1 - i, by omega, by omega, by omega,
    h2, h1⟩

/-! ## Rank-Count Definitions via Up-Flip Distance -/

/-- Number of tilings reachable from `T₀` by exactly `r` up-flips. -/
noncomputable def rankCountFrom (B : Board) (T₀ : Tiling B) (r : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun T : Tiling B => UpFlipPath B r T₀ T).card

/-- The flip-rank count `r_k` of a board `B`: number of tilings `T` such that there exists
a unique minimal tiling `T₀` of `B` and `UpFlipPath B k T₀ T`. -/
noncomputable def tilingRankCount (B : Board) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun T : Tiling B =>
    ∃ T₀ : Tiling B, (∀ T' : Tiling B, IsMinimalTiling B T' ↔ T' = T₀) ∧
      UpFlipPath B k T₀ T).card

theorem tilingRankCount_eq_rankCountFrom {B : Board} {T₀ : Tiling B}
    (huniq : ∀ T' : Tiling B, IsMinimalTiling B T' ↔ T' = T₀) (k : ℕ) :
    tilingRankCount B k = rankCountFrom B T₀ k := by
  classical
  unfold tilingRankCount rankCountFrom
  congr 1
  ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨T₁, huniq₁, hpath⟩
    have hEq : T₁ = T₀ := (huniq T₁).mp ((huniq₁ T₁).mpr rfl)
    exact hEq ▸ hpath
  · intro hpath
    exact ⟨T₀, huniq, hpath⟩

/-- The flip-rank counts `[r_0, r_1, ..., r_M]` through the supplied cutoff `M`. -/
noncomputable def rankCountList (B : Board) (maxRank : ℕ) : List ℕ :=
  List.ofFn fun k : Fin (maxRank + 1) => tilingRankCount B k.val

/-- **Open Conjecture (Domino Flips on a Rectangle, widths `m, n ≥ 4` open):**
For every `m × n` rectangular board with `m ≥ 1`, `n ≥ 1`, and `Even (m * n)`,
let `M` be its maximum flip-rank; then the rank counts `r_0, r_1, ..., r_M` are unimodal. -/
def DominoUnimodalityConjecture : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Even (m * n) →
    ∃ M : ℕ, (∀ k > M, tilingRankCount (rectBoard m n) k = 0) ∧
      IsUnimodal (rankCountList (rectBoard m n) M)

end DominoFlips
