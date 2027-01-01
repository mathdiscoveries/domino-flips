/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DominoFlips.Width3Lattice
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Exact Generating Function, Transfer Matrix, and Recurrences for `3 × 2k` (Phase 4 Theorem 2 & Checker A2)

Working in the Laurent polynomial ring `LPoly := LaurentPolynomial ℤ` (`ℤ[q, q⁻¹]`):

- Defines `qPow n`, `uPoly = q + q⁻¹`, `cPoly = q² + q + q⁻¹ + q⁻²`, and the centred odd-width
  flat blocks `blockPoly j = q⁻ʲ + ... + qʲ` (`[2j + 1]`).
- Proves the block-multiplication (Clebsch-Gordan) formula `blockPoly_mul_of_le`, symmetry,
  and the exact characterization of symmetric unimodal decompositions into `blockPoly j`.
- Defines the centred rank-generating Laurent polynomial `S k` of `Width3Vec k` (`3 × 2k`),
  bridging directly to actual domino tiling counts via `tilingRankCount_width3_eq_S_coeff`.
- Proves **Phase 4 Theorem 2**:
  - 3-state splitting recurrence (`S0`, `Spos`, `Sneg`) and `3 × 3` transfer matrix `Tmat` with
    `trace = [5]`, sum of principal `2 × 2` minors `= [5]`, `det = 1`.
  - Exact increment formula `D (k + 1) = uPoly * V k` where `V 0 = 1, V 1 = c, V (n+2) = c V (n+1) - V n`.
  - Three-term recurrence `S (k + 3) = [5] * (S (k + 2) - S (k + 1)) + S k`.
  - Exact formal power series identity
    `(1 - X) * (1 - c X + X²) * S_series = (1 - q² X) * (1 - q⁻² X)`.
  - Exact OEIS A001835 tiling-count recurrence for `k ≥ 1`, `|Tiling (3 × 2(k+2))| + |Tiling (3 × 2k)| = 4 |Tiling (3 × 2(k+1))|`.
- Proves **Checker's Addition A2 (`no_blockNonneg_3x3_matrix`)**: no `3 × 3` matrix over `LPoly`
  with block-nonnegative entries has trace `[5]` and principal `2 × 2` minor sum `[5]`.
-/

@[expose] public section

noncomputable section

namespace DominoFlips

/-- Integer Laurent polynomials `ℤ[q, q⁻¹]`. -/
abbrev LPoly := LaurentPolynomial ℤ

/-- Monomial `q^n` in `LPoly`. -/
def qPow (n : ℤ) : LPoly := LaurentPolynomial.T n

theorem qPow_zero : qPow 0 = 1 := LaurentPolynomial.T_zero

theorem qPow_add (m n : ℤ) : qPow (m + n) = qPow m * qPow n := LaurentPolynomial.T_add m n

theorem qPow_sub (m n : ℤ) : qPow (m - n) = qPow m * qPow (-n) := LaurentPolynomial.T_sub m n

theorem coeff_qPow (n s : ℤ) : (qPow n).coeff s = if n = s then 1 else 0 := by
  change (Finsupp.single n (1 : ℤ)) s = if n = s then 1 else 0
  rw [Finsupp.single_apply]

theorem coeff_sum_LPoly {ι : Type*} (s : Finset ι) (f : ι → LPoly) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change ((f a).coeff + (∑ i ∈ t, f i).coeff) n = _
    rw [Finsupp.add_apply, ih]

theorem coeff_add_LPoly (f g : LPoly) (n : ℤ) : (f + g).coeff n = f.coeff n + g.coeff n := rfl

theorem coeff_sub_LPoly (f g : LPoly) (n : ℤ) : (f - g).coeff n = f.coeff n - g.coeff n := rfl

theorem coeff_neg_LPoly (f : LPoly) (n : ℤ) : (-f).coeff n = -f.coeff n := rfl

theorem coeff_C_mul_LPoly (a : ℤ) (f : LPoly) (n : ℤ) :
    (LaurentPolynomial.C a * f).coeff n = a * f.coeff n := by
  rw [← LaurentPolynomial.smul_eq_C_mul]
  rfl

theorem coeff_natCast_mul_LPoly (a : ℕ) (f : LPoly) (n : ℤ) :
    ((a : LPoly) * f).coeff n = (a : ℤ) * f.coeff n := by
  have h : (a : LPoly) = LaurentPolynomial.C (a : ℤ) := by simp
  rw [h, coeff_C_mul_LPoly]

theorem coeff_qPow_mul (m : ℤ) (f : LPoly) (s : ℤ) :
    (qPow m * f).coeff s = f.coeff (s - m) := by
  induction f using LaurentPolynomial.induction_on' with
  | C_mul_T n r =>
    have h1 : qPow m * (LaurentPolynomial.C r * LaurentPolynomial.T n) =
        LaurentPolynomial.C r * LaurentPolynomial.T (m + n) := by
      unfold qPow
      rw [LaurentPolynomial.T_add]
      ring
    rw [h1, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    change (Finsupp.single (m + n) r) s = (Finsupp.single n r) (s - m)
    simp only [Finsupp.single_apply]
    split_ifs <;> omega
  | add f g ihf ihg =>
    rw [mul_add, coeff_add_LPoly, coeff_add_LPoly, ihf, ihg]

/-! ## Key Polynomials: `u`, `c`, and Centred Odd-Width Blocks `[2j + 1]` -/

/-- `u = q + q⁻¹`. -/
def uPoly : LPoly := qPow 1 + qPow (-1)

/-- `c = q² + q + q⁻¹ + q⁻²`. -/
def cPoly : LPoly := qPow 2 + qPow 1 + qPow (-1) + qPow (-2)

/-- Centred odd-width flat block `[2j + 1] = q⁻ʲ + q⁻ʲ⁺¹ + ... + qʲ`. -/
def blockPoly (j : ℕ) : LPoly := ∑ s ∈ Finset.Icc (-(j : ℤ)) (j : ℤ), qPow s

theorem cPoly_eq_uPoly : cPoly = uPoly * (uPoly + 1) - 2 := by
  unfold cPoly uPoly
  have h1 : qPow 1 * qPow 1 = qPow 2 := (qPow_add 1 1).symm
  have h2 : qPow 1 * qPow (-1) = 1 := by rw [← qPow_add]; simp [qPow_zero]
  have h3 : qPow (-1) * qPow 1 = 1 := by rw [← qPow_add]; simp [qPow_zero]
  have h4 : qPow (-1) * qPow (-1) = qPow (-2) := (qPow_add (-1) (-1)).symm
  calc
    qPow 2 + qPow 1 + qPow (-1) + qPow (-2)
      = (qPow 1 * qPow 1) + qPow 1 + qPow (-1) + (qPow (-1) * qPow (-1)) := by rw [h1, h4]
    _ = (qPow 1 * qPow 1 + qPow 1 * qPow (-1) + qPow (-1) * qPow 1 + qPow (-1) * qPow (-1)) +
        (qPow 1 + qPow (-1)) - 2 := by rw [h2, h3]; ring
    _ = (qPow 1 + qPow (-1)) * (qPow 1 + qPow (-1) + 1) - 2 := by ring

theorem blockPoly_zero : blockPoly 0 = 1 := by
  simp [blockPoly, qPow_zero]

theorem blockPoly_one : blockPoly 1 = qPow 1 + 1 + qPow (-1) := by
  unfold blockPoly
  have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    qPow_zero]
  ring

theorem blockPoly_two : blockPoly 2 = cPoly + 1 := by
  unfold blockPoly cPoly
  have hIcc : Finset.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ) = {-2, -1, 0, 1, 2} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    qPow_zero]
  ring

theorem coeff_blockPoly (j : ℕ) (s : ℤ) :
    (blockPoly j).coeff s = if |s| ≤ (j : ℤ) then 1 else 0 := by
  unfold blockPoly
  rw [coeff_sum_LPoly]
  have hcongr : ∀ t ∈ Finset.Icc (-(j : ℤ)) (j : ℤ),
      (qPow t).coeff s = if t = s then 1 else 0 := fun t _ => coeff_qPow t s
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
  simp only [Finset.mem_Icc, abs_le]

theorem blockPoly_succ (j : ℕ) :
    blockPoly (j + 1) = blockPoly j + qPow ((j + 1 : ℕ) : ℤ) + qPow (-((j + 1 : ℕ) : ℤ)) := by
  apply LaurentPolynomial.ext
  intro s
  simp only [coeff_add_LPoly, coeff_blockPoly, coeff_qPow, abs_le]
  split_ifs <;> omega

/-- **Clebsch-Gordan / Block Multiplication Formula**:
for `a ≤ b`, `[2a + 1] * [2b + 1] = ∑_{r=0}^{2a} [2(a + b - r) + 1]`. -/
theorem blockPoly_mul_of_le {a b : ℕ} (hab : a ≤ b) :
    blockPoly a * blockPoly b = ∑ r ∈ Finset.range (2 * a + 1), blockPoly (a + b - r) := by
  induction a with
  | zero =>
    simp [blockPoly_zero]
  | succ a ih =>
    have hab' : a ≤ b := by omega
    rw [blockPoly_succ a, add_mul, add_mul, ih hab']
    have hstep : (qPow ((a + 1 : ℕ) : ℤ) + qPow (-((a + 1 : ℕ) : ℤ))) * blockPoly b =
        blockPoly (a + 1 + b) + blockPoly (b - (a + 1)) := by
      apply LaurentPolynomial.ext
      intro s
      rw [add_mul, coeff_add_LPoly, coeff_add_LPoly, coeff_qPow_mul, coeff_qPow_mul,
        coeff_blockPoly, coeff_blockPoly, coeff_blockPoly, coeff_blockPoly]
      have hcast : ((b - (a + 1) : ℕ) : ℤ) = (b : ℤ) - ((a + 1 : ℕ) : ℤ) := by omega
      rw [hcast]
      simp only [abs_le]
      split_ifs <;> omega
    have h1 : ∑ r ∈ Finset.range (2 * a + 1), blockPoly (a + b - r) +
        qPow ((a + 1 : ℕ) : ℤ) * blockPoly b + qPow (-((a + 1 : ℕ) : ℤ)) * blockPoly b =
        (∑ r ∈ Finset.range (2 * a + 1), blockPoly (a + b - r)) +
        (blockPoly (a + 1 + b) + blockPoly (b - (a + 1))) := by
      rw [← hstep]; ring
    rw [h1]
    have hrange : 2 * (a + 1) + 1 = (2 * a + 1 + 1) + 1 := by omega
    conv_rhs => rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ']
    have hlast : a + 1 + b - (2 * a + 1 + 1) = b - (a + 1) := by omega
    have hfirst : a + 1 + b - 0 = a + 1 + b := by omega
    have hmid : ∑ k ∈ Finset.range (2 * a + 1), blockPoly (a + 1 + b - (k + 1)) =
        ∑ r ∈ Finset.range (2 * a + 1), blockPoly (a + b - r) :=
      Finset.sum_congr rfl fun k _ => by congr 1; omega
    rw [hlast, hfirst, hmid]
    ring

/-! ## Symmetry and Block Decomposition Lemmas -/

/-- A Laurent polynomial is symmetric (palindromic) if `coeff (-s) = coeff s` for all `s : ℤ`. -/
def IsSymmLP (f : LPoly) : Prop :=
  ∀ s : ℤ, f.coeff (-s) = f.coeff s

/-- Nonnegative integer linear combination of centred odd-width blocks `[2j + 1]`. -/
def IsBlockNonneg (f : LPoly) : Prop :=
  ∃ (N : ℕ) (m : ℕ → ℕ), f = ∑ j ∈ Finset.range N, (m j : LPoly) * blockPoly j

theorem isBlockNonneg_zero : IsBlockNonneg 0 := ⟨0, fun _ => 0, by simp⟩

theorem isBlockNonneg_blockPoly (j : ℕ) : IsBlockNonneg (blockPoly j) :=
  ⟨j + 1, fun i => if i = j then 1 else 0, by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hne; simp [hne]
    · intro h; simp at h⟩

theorem isBlockNonneg_add {f g : LPoly} (hf : IsBlockNonneg f) (hg : IsBlockNonneg g) :
    IsBlockNonneg (f + g) := by
  rcases hf with ⟨N₁, m₁, rfl⟩
  rcases hg with ⟨N₂, m₂, rfl⟩
  let N := max N₁ N₂
  refine ⟨N, fun j => (if j < N₁ then m₁ j else 0) + (if j < N₂ then m₂ j else 0), ?_⟩
  have h1' : ∑ j ∈ Finset.range N, ((if j < N₁ then m₁ j else 0 : ℕ) : LPoly) * blockPoly j =
      ∑ j ∈ Finset.range N₁, (m₁ j : LPoly) * blockPoly j := by
    symm
    calc
      ∑ j ∈ Finset.range N₁, (m₁ j : LPoly) * blockPoly j
        = ∑ j ∈ Finset.range N₁, ((if j < N₁ then m₁ j else 0 : ℕ) : LPoly) * blockPoly j :=
          Finset.sum_congr rfl fun j hj => by simp only [Finset.mem_range.mp hj, ↓reduceIte]
      _ = ∑ j ∈ Finset.range N, ((if j < N₁ then m₁ j else 0 : ℕ) : LPoly) * blockPoly j :=
          Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hnot => by
            have hj : ¬ j < N₁ := by simpa [Finset.mem_range] using hnot
            simp [hj]
  have h2' : ∑ j ∈ Finset.range N, ((if j < N₂ then m₂ j else 0 : ℕ) : LPoly) * blockPoly j =
      ∑ j ∈ Finset.range N₂, (m₂ j : LPoly) * blockPoly j := by
    symm
    calc
      ∑ j ∈ Finset.range N₂, (m₂ j : LPoly) * blockPoly j
        = ∑ j ∈ Finset.range N₂, ((if j < N₂ then m₂ j else 0 : ℕ) : LPoly) * blockPoly j :=
          Finset.sum_congr rfl fun j hj => by simp only [Finset.mem_range.mp hj, ↓reduceIte]
      _ = ∑ j ∈ Finset.range N, ((if j < N₂ then m₂ j else 0 : ℕ) : LPoly) * blockPoly j :=
          Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hnot => by
            have hj : ¬ j < N₂ := by simpa [Finset.mem_range] using hnot
            simp [hj]
  rw [← h1', ← h2', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem isBlockNonneg_natMul {f : LPoly} (c : ℕ) (hf : IsBlockNonneg f) :
    IsBlockNonneg ((c : LPoly) * f) := by
  rcases hf with ⟨N, m, rfl⟩
  refine ⟨N, fun j => c * m j, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

theorem isBlockNonneg_mul {f g : LPoly} (hf : IsBlockNonneg f) (hg : IsBlockNonneg g) :
    IsBlockNonneg (f * g) := by
  have hbb : ∀ a b : ℕ, IsBlockNonneg (blockPoly a * blockPoly b) := by
    intro a b
    have hsum : ∀ {x y : ℕ}, x ≤ y → IsBlockNonneg (blockPoly x * blockPoly y) := by
      intro x y hxy
      rw [blockPoly_mul_of_le hxy]
      induction (2 * x + 1) with
      | zero => simpa using isBlockNonneg_zero
      | succ n ih =>
        rw [Finset.sum_range_succ]
        exact isBlockNonneg_add ih (isBlockNonneg_blockPoly _)
    rcases le_total a b with h | h
    · exact hsum h
    · rw [mul_comm]; exact hsum h
  rcases hf with ⟨N₁, m₁, rfl⟩
  rcases hg with ⟨N₂, m₂, rfl⟩
  have hrow : ∀ n K : ℕ,
      IsBlockNonneg (∑ k ∈ Finset.range K,
        (m₁ n : LPoly) * blockPoly n * ((m₂ k : LPoly) * blockPoly k)) := by
    intro n K
    induction K with
    | zero => simpa using isBlockNonneg_zero
    | succ k ihk =>
      rw [Finset.sum_range_succ]
      refine isBlockNonneg_add ihk ?_
      have hre : (m₁ n : LPoly) * blockPoly n * ((m₂ k : LPoly) * blockPoly k) =
          ((m₁ n * m₂ k : ℕ) : LPoly) * (blockPoly n * blockPoly k) := by
        push_cast; ring
      rw [hre]
      exact isBlockNonneg_natMul _ (hbb n k)
  rw [Finset.sum_mul]
  induction N₁ with
  | zero => simpa using isBlockNonneg_zero
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine isBlockNonneg_add ih ?_
    rw [Finset.mul_sum]
    exact hrow n N₂

/-- Every block-nonnegative Laurent polynomial is symmetric and its coefficients are
nonnegative and monotone nonincreasing away from exponent `0`. -/
theorem symm_and_unimodal_of_blockDecomp {f : LPoly} {N : ℕ} {m : ℕ → ℕ}
    (h : f = ∑ j ∈ Finset.range N, (m j : LPoly) * blockPoly j) :
    IsSymmLP f ∧
    (∀ s : ℤ, 0 ≤ f.coeff s) ∧
    (∀ a b : ℕ, a ≤ b → f.coeff (b : ℤ) ≤ f.coeff (a : ℤ)) := by
  have hcoeff : ∀ s : ℤ,
      f.coeff s = ∑ j ∈ Finset.range N, if |s| ≤ (j : ℤ) then (m j : ℤ) else 0 := by
    intro s
    rw [h, coeff_sum_LPoly]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_natCast_mul_LPoly, coeff_blockPoly]
    split_ifs <;> ring
  refine ⟨?_, ?_, ?_⟩
  · intro s
    rw [hcoeff (-s), hcoeff s]
    simp only [abs_neg]
  · intro s
    rw [hcoeff s]
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs <;> omega
  · intro a b hab
    rw [hcoeff (b : ℤ), hcoeff (a : ℤ)]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [abs_le]
    split_ifs <;> omega

/-- Conversely, any symmetric Laurent polynomial vanishing for `|s| ≥ N` whose first differences
`coeff j - coeff (j + 1) = m j` decomposes identically into `∑ j < N, m j * blockPoly j`. -/
theorem blockDecomp_of_symm_diff {f : LPoly} {N : ℕ} {m : ℕ → ℕ}
    (hsymm : IsSymmLP f)
    (hvan : ∀ s : ℤ, (N : ℤ) ≤ |s| → f.coeff s = 0)
    (hdiff : ∀ j < N, f.coeff (j : ℤ) - f.coeff ((j + 1 : ℕ) : ℤ) = (m j : ℤ)) :
    f = ∑ j ∈ Finset.range N, (m j : LPoly) * blockPoly j := by
  apply LaurentPolynomial.ext
  intro s
  rw [coeff_sum_LPoly]
  have hcongr : ∀ j ∈ Finset.range N,
      ((m j : LPoly) * blockPoly j).coeff s =
      if s.natAbs ≤ j then f.coeff (j : ℤ) - f.coeff ((j + 1 : ℕ) : ℤ) else 0 := by
    intro j hj
    rw [coeff_natCast_mul_LPoly, coeff_blockPoly, ← hdiff j (Finset.mem_range.mp hj)]
    have habs : |s| ≤ (j : ℤ) ↔ s.natAbs ≤ j := by rw [abs_le]; omega
    simp only [habs]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hcongr]
  have hfs : f.coeff s = f.coeff (s.natAbs : ℤ) := by
    by_cases hs : 0 ≤ s
    · have : (s.natAbs : ℤ) = s := Int.natAbs_of_nonneg hs
      rw [this]
    · have : (s.natAbs : ℤ) = -s := by omega
      rw [this, hsymm s]
  rw [hfs]
  by_cases hlt : s.natAbs < N
  · have htele : ∀ d : ℕ, s.natAbs + d ≤ N →
        (∑ j ∈ Finset.range (s.natAbs + d),
          if s.natAbs ≤ j then f.coeff (j : ℤ) - f.coeff ((j + 1 : ℕ) : ℤ) else 0) =
        f.coeff (s.natAbs : ℤ) - f.coeff ((s.natAbs + d : ℕ) : ℤ) := by
      intro d
      induction d with
      | zero =>
        intro _
        simp only [Nat.add_zero, sub_self]
        refine Finset.sum_eq_zero fun j hj => ?_
        have : ¬ s.natAbs ≤ j := by rw [Finset.mem_range] at hj; omega
        simp [this]
      | succ d ih =>
        intro hd
        rw [show s.natAbs + (d + 1) = (s.natAbs + d) + 1 by omega, Finset.sum_range_succ,
          ih (by omega)]
        have hge : s.natAbs ≤ s.natAbs + d := by omega
        simp only [hge, ↓reduceIte]
        ring
    have hN := htele (N - s.natAbs) (by omega)
    rw [show s.natAbs + (N - s.natAbs) = N by omega] at hN
    rw [hN, hvan (N : ℤ) (by simp)]
    ring
  · rw [hvan (s.natAbs : ℤ) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega)]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have : ¬ s.natAbs ≤ j := by rw [Finset.mem_range] at hj; omega
    simp [this]

/-! ## The Rank Polynomial `S_k`, Splitting Recurrence, and Transfer Matrix `T` (Theorem 2) -/

/-- Centred rank-generating Laurent polynomial `S_k(q)` of the `3 × 2k` board (`S_0 = 1`). -/
def S : ℕ → LPoly
  | 0 => 1
  | k + 1 => ∑ v : Width3Vec (k + 1), qPow v.coordSum

/-- Exact bridge from actual domino tiling flip-rank counts on `rectBoard 3 (2 * k)` to `(S k).coeff`. -/
theorem tilingRankCount_width3_eq_S_coeff {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    (tilingRankCount (rectBoard 3 (2 * k)) r : ℤ) =
      (S k).coeff ((r : ℤ) - ((2 * k - 1 : ℕ) : ℤ)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [tilingRankCount_width3_eq_card hk r, S, coeff_sum_LPoly]
  have hcongr : ∀ v : Width3Vec (k' + 1),
      (qPow v.coordSum).coeff ((r : ℤ) - ((2 * (k' + 1) - 1 : ℕ) : ℤ)) =
      if v.coordSum = (r : ℤ) - ((2 * (k' + 1) - 1 : ℕ) : ℤ) then 1 else 0 :=
    fun v => coeff_qPow v.coordSum _
  rw [Finset.sum_congr rfl fun v _ => hcongr v, Finset.card_filter]
  simp

/-- Symmetry `S_k(q⁻¹) = S_k(q)` directly via coordinate negation `v ↦ -v` on `Width3Vec k`. -/
theorem S_symm (k : ℕ) : IsSymmLP (S k) := by
  cases k with
  | zero =>
    intro s
    change (qPow 0).coeff (-s) = (qPow 0).coeff s
    simp only [coeff_qPow]
    split_ifs <;> omega
  | succ k' =>
    intro s
    rw [S, coeff_sum_LPoly, coeff_sum_LPoly]
    refine Finset.sum_equiv
      { toFun := Width3Vec.negate
        invFun := Width3Vec.negate
        left_inv := Width3Vec.negate_negate
        right_inv := Width3Vec.negate_negate }
      (fun _ => by simp)
      (fun v _ => ?_)
    simp only [Equiv.coe_fn_mk, Width3Vec.coordSum_negate, coeff_qPow]
    split_ifs <;> omega

/-- For positive `k`, sum the weights of vectors ending at `t`. At `k = 0` the zero state receives 1 and the other states receive 0. -/
def Slast (t : Tri) : ℕ → LPoly
  | 0 => if t = .zero then 1 else 0
  | k + 1 =>
      ∑ v ∈ Finset.univ.filter (fun v : Width3Vec (k + 1) => v.val ⟨2 * k, by omega⟩ = t),
        qPow v.coordSum

def S0 (k : ℕ) : LPoly := Slast .zero k
def Spos (k : ℕ) : LPoly := Slast .pos k
def Sneg (k : ℕ) : LPoly := Slast .neg k

theorem S_eq_split (k : ℕ) : S k = S0 k + Spos k + Sneg k := by
  cases k with
  | zero => simp [S, S0, Spos, Sneg, Slast]
  | succ k' =>
    dsimp only [S, S0, Spos, Sneg, Slast]
    have hdisj01 : Disjoint
        (Finset.univ.filter fun v : Width3Vec (k' + 1) => v.val ⟨2 * k', by omega⟩ = .zero)
        (Finset.univ.filter fun v : Width3Vec (k' + 1) => v.val ⟨2 * k', by omega⟩ = .pos) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; cases h2
    have hdisj012 : Disjoint
        ((Finset.univ.filter fun v : Width3Vec (k' + 1) => v.val ⟨2 * k', by omega⟩ = .zero) ∪
         (Finset.univ.filter fun v : Width3Vec (k' + 1) => v.val ⟨2 * k', by omega⟩ = .pos))
        (Finset.univ.filter fun v : Width3Vec (k' + 1) => v.val ⟨2 * k', by omega⟩ = .neg) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with h1 | h1 <;> (rw [h1] at h2; cases h2)
    have huniv : (Finset.univ : Finset (Width3Vec (k' + 1))) =
        ((Finset.univ.filter fun v : Width3Vec (k' + 1) => v.val ⟨2 * k', by omega⟩ = .zero) ∪
         (Finset.univ.filter fun v : Width3Vec (k' + 1) => v.val ⟨2 * k', by omega⟩ = .pos)) ∪
        (Finset.univ.filter fun v : Width3Vec (k' + 1) => v.val ⟨2 * k', by omega⟩ = .neg) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      cases v.val ⟨2 * k', by omega⟩ <;> simp
    conv_lhs => rw [huniv]
    rw [Finset.sum_union hdisj012, Finset.sum_union hdisj01]

/-- Helper: restrict `v ∈ Width3Vec (k + 2)` to its prefix in `Width3Vec (k + 1)`. -/
def dropLast2 {k : ℕ} (v : Width3Vec (k + 2)) : Width3Vec (k + 1) where
  val := fun p => v.val ⟨p.val, by omega⟩
  bond := by
    intro i hi hne
    have hi2 : 2 * i + 2 < 2 * (k + 2) - 1 := by omega
    exact v.bond i hi2 hne

/-- Helper: extend `v' ∈ Width3Vec (k + 1)` by `(b, s)` when `(b = .zero) ∨ (b = s ∧ v' last = s)`. -/
def extendLast2 {k : ℕ} (v' : Width3Vec (k + 1)) (b s : Tri)
    (hvalid : b = .zero ∨ (b = s ∧ v'.val ⟨2 * k, by omega⟩ = s)) : Width3Vec (k + 2) where
  val := fun p =>
    if h : p.val < 2 * (k + 1) - 1 then v'.val ⟨p.val, h⟩
    else if p.val = 2 * k + 1 then b
    else s
  bond := by
    intro i hi hne
    by_cases hlast : i = k
    · subst hlast
      have h1 : ¬ (2 * i + 1 < 2 * (i + 1) - 1) := by omega
      have h0 : 2 * i < 2 * (i + 1) - 1 := by omega
      have h2 : ¬ (2 * i + 2 < 2 * (i + 1) - 1) := by omega
      have h2ne : 2 * i + 2 ≠ 2 * i + 1 := by omega
      simp only [h1, h0, h2, h2ne, ↓reduceDIte, ↓reduceIte] at hne ⊢
      rcases hvalid with rfl | ⟨rfl, hlastv⟩
      · exact absurd rfl hne
      · exact ⟨hlastv, rfl⟩
    · have hi' : 2 * i + 2 < 2 * (k + 1) - 1 := by omega
      have h1 : 2 * i + 1 < 2 * (k + 1) - 1 := by omega
      have h0 : 2 * i < 2 * (k + 1) - 1 := by omega
      simp only [h1, h0, hi', ↓reduceDIte] at hne ⊢
      exact v'.bond i hi' hne

theorem coordSum_extendLast2 {k : ℕ} (v' : Width3Vec (k + 1)) (b s : Tri)
    (hvalid : b = .zero ∨ (b = s ∧ v'.val ⟨2 * k, by omega⟩ = s)) :
    (extendLast2 v' b s hvalid).coordSum = v'.coordSum + b.toInt + s.toInt := by
  unfold Width3Vec.coordSum
  have hsum : ∀ (f : Fin (2 * (k + 2) - 1) → ℤ),
      (∑ p : Fin (2 * (k + 2) - 1), f p) =
      (∑ p : Fin (2 * (k + 1) - 1), f ⟨p.val, by omega⟩) +
      f ⟨2 * k + 1, by omega⟩ + f ⟨2 * k + 2, by omega⟩ := by
    intro f
    let g : ℕ → ℤ := fun j => if h : j < 2 * (k + 2) - 1 then f ⟨j, h⟩ else 0
    have hL : (∑ p : Fin (2 * (k + 2) - 1), f p) = ∑ j ∈ Finset.range (2 * (k + 2) - 1), g j := by
      rw [← Fin.sum_univ_eq_sum_range g (2 * (k + 2) - 1)]
      refine Finset.sum_congr rfl fun p _ => by simp [g, p.isLt]
    have hR : (∑ p : Fin (2 * (k + 1) - 1), f ⟨p.val, by omega⟩) =
        ∑ j ∈ Finset.range (2 * (k + 1) - 1), g j := by
      rw [← Fin.sum_univ_eq_sum_range g (2 * (k + 1) - 1)]
      refine Finset.sum_congr rfl fun p _ => by
        simp [g, show p.val < 2 * (k + 2) - 1 by omega]
    rw [hL, hR]
    conv_lhs => rw [show 2 * (k + 2) - 1 = (2 * (k + 1) - 1) + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hlt1 : 2 * (k + 1) - 1 < 2 * (k + 2) - 1 := by omega
    have hlt2 : 2 * (k + 1) - 1 + 1 < 2 * (k + 2) - 1 := by omega
    have hg1 : g (2 * (k + 1) - 1) = f ⟨2 * k + 1, by omega⟩ := by
      simp only [g, hlt1, ↓reduceDIte]
      exact congrArg f (Fin.ext (by dsimp only; omega))
    have hg2 : g (2 * (k + 1) - 1 + 1) = f ⟨2 * k + 2, by omega⟩ := by
      simp only [g, hlt2, ↓reduceDIte]
      exact congrArg f (Fin.ext (by dsimp only; omega))
    rw [hg1, hg2]
  rw [hsum]
  have hp : ∀ p : Fin (2 * (k + 1) - 1),
      ((extendLast2 v' b s hvalid).val ⟨p.val, by omega⟩).toInt = (v'.val p).toInt := by
    intro p; simp [extendLast2, p.isLt]
  have hb : ((extendLast2 v' b s hvalid).val ⟨2 * k + 1, by omega⟩).toInt = b.toInt := by
    simp [extendLast2, show ¬ (2 * k + 1 < 2 * (k + 1) - 1) by omega]
  have hs : ((extendLast2 v' b s hvalid).val ⟨2 * k + 2, by omega⟩).toInt = s.toInt := by
    simp [extendLast2, show ¬ (2 * k + 2 < 2 * (k + 1) - 1) by omega]
  rw [Finset.sum_congr rfl fun p _ => hp p, hb, hs]

/-- **3-State Splitting Recurrence (Phase 4 Theorem 2)**: `S0 (k + 1) = S k`. -/
theorem S0_succ (k : ℕ) : S0 (k + 1) = S k := by
  cases k with
  | zero =>
    dsimp only [S0, Slast, S]
    have hfilt : (Finset.univ.filter fun v : Width3Vec 1 => v.val ⟨0, by omega⟩ = .zero) =
        {Width3Vec.zeroVec 1} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hv; ext p; have hp : p = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hp, hv]; rfl
      · rintro rfl; rfl
    rw [hfilt, Finset.sum_singleton, Width3Vec.coordSum_zeroVec, qPow_zero]
  | succ k' =>
    dsimp only [S0, Slast, S]
    refine Finset.sum_bij
      (fun v _ => dropLast2 v)
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_ ?_
    · intro v₁ hv₁ v₂ hv₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      have hb1 : v₁.val ⟨2 * k' + 1, by omega⟩ = .zero := by
        by_contra hne
        have hbd := (v₁.bond k' (by omega) hne).2
        have hidx : (⟨2 * (k' + 1), by omega⟩ : Fin (2 * (k' + 2) - 1)) = ⟨2 * k' + 2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at hv₁; rw [hv₁] at hbd; exact hne hbd.symm
      have hb2 : v₂.val ⟨2 * k' + 1, by omega⟩ = .zero := by
        by_contra hne
        have hbd := (v₂.bond k' (by omega) hne).2
        have hidx : (⟨2 * (k' + 1), by omega⟩ : Fin (2 * (k' + 2) - 1)) = ⟨2 * k' + 2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at hv₂; rw [hv₂] at hbd; exact hne hbd.symm
      ext p
      by_cases hp : p.val < 2 * (k' + 1) - 1
      · exact congrArg (fun w : Width3Vec (k' + 1) => w.val ⟨p.val, hp⟩) hEq
      · by_cases hp1 : p.val = 2 * k' + 1
        · have heq_p : p = ⟨2 * k' + 1, by omega⟩ := Fin.ext hp1
          rw [heq_p, hb1, hb2]
        · have heq_p : p = ⟨2 * (k' + 1), by omega⟩ := Fin.ext (by dsimp only; have := p.isLt; omega)
          rw [heq_p, hv₁, hv₂]
    · intro v' _
      refine ⟨extendLast2 v' .zero .zero (Or.inl rfl), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, extendLast2]
        have hlt : ¬ (2 * (k' + 1) < 2 * (k' + 1) - 1) := by omega
        have hne : 2 * (k' + 1) ≠ 2 * k' + 1 := by omega
        simp only [hlt, ↓reduceDIte, hne, ↓reduceIte]
      · ext p; simp [dropLast2, extendLast2]
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hb : v.val ⟨2 * k' + 1, by omega⟩ = .zero := by
        by_contra hne
        have hbd := (v.bond k' (by omega) hne).2
        have hidx : (⟨2 * (k' + 1), by omega⟩ : Fin (2 * (k' + 2) - 1)) = ⟨2 * k' + 2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at hv; rw [hv] at hbd; exact hne hbd.symm
      have hv_eq : v = extendLast2 (dropLast2 v) .zero .zero (Or.inl rfl) := by
        ext p
        by_cases hp : p.val < 2 * (k' + 1) - 1
        · simp [extendLast2, dropLast2, hp]
        · by_cases hp1 : p.val = 2 * k' + 1
          · have heq_p : p = ⟨2 * k' + 1, by omega⟩ := Fin.ext hp1
            rw [heq_p, hb]; simp [extendLast2, show ¬ (2 * k' + 1 < 2 * (k' + 1) - 1) by omega]
          · have heq_p : p = ⟨2 * (k' + 1), by omega⟩ := Fin.ext (by dsimp only; have := p.isLt; omega)
            rw [heq_p, hv]
            simp only [extendLast2, show ¬ (2 * (k' + 1) < 2 * (k' + 1) - 1) by omega, ↓reduceDIte,
              show 2 * (k' + 1) ≠ 2 * k' + 1 by omega, ↓reduceIte]
      have hcs : v.coordSum = (dropLast2 v).coordSum := by
        conv_lhs => rw [hv_eq]
        rw [coordSum_extendLast2]
        simp [Tri.toInt]
      rw [hcs]

private theorem Slast_nonzero_succ (t : Tri) (ht : t ≠ .zero) (k : ℕ) :
    Slast t (k + 1) = qPow t.toInt * S k + qPow (2 * t.toInt) * Slast t k := by
  cases k with
  | zero =>
    dsimp only [Slast, S]
    simp only [ht, ↓reduceIte, mul_one, mul_zero, add_zero]
    have hfilt : (Finset.univ.filter fun v : Width3Vec 1 => v.val ⟨0, by omega⟩ = t) =
        {⟨fun _ => t, fun _ hi _ => by omega⟩} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hv; ext p; have hp : p = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hp, hv]
      · rintro rfl; rfl
    rw [hfilt, Finset.sum_singleton]
    simp [Width3Vec.coordSum]
  | succ k' =>
    dsimp only [Slast, S]
    let A0 := Finset.univ.filter fun v : Width3Vec (k' + 2) =>
      v.val ⟨2 * (k' + 1), by omega⟩ = t ∧ v.val ⟨2 * k' + 1, by omega⟩ = .zero
    let At := Finset.univ.filter fun v : Width3Vec (k' + 2) =>
      v.val ⟨2 * (k' + 1), by omega⟩ = t ∧ v.val ⟨2 * k' + 1, by omega⟩ = t
    have hdisj : Disjoint A0 At := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [A0, At, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact ht (h2.2.symm.trans h1.2)
    have hunion : (Finset.univ.filter fun v : Width3Vec (k' + 2) => v.val ⟨2 * (k' + 1), by omega⟩ = t) =
        A0 ∪ At := by
      ext v
      simp only [A0, At, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hv
        by_cases hb : v.val ⟨2 * k' + 1, by omega⟩ = .zero
        · exact Or.inl ⟨hv, hb⟩
        · have hbd := (v.bond k' (by omega) hb).2
          have hidx : (⟨2 * (k' + 1), by omega⟩ : Fin (2 * (k' + 2) - 1)) = ⟨2 * k' + 2, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx] at hv; rw [hv] at hbd
          exact Or.inr ⟨hidx ▸ hv, hbd.symm⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    rw [hunion, Finset.sum_union hdisj, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_bij (fun v _ => dropLast2 v) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ hEq
        simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        ext p
        by_cases hp : p.val < 2 * (k' + 1) - 1
        · exact congrArg (fun w : Width3Vec (k' + 1) => w.val ⟨p.val, hp⟩) hEq
        · by_cases hp1 : p.val = 2 * k' + 1
          · have heq_p : p = ⟨2 * k' + 1, by omega⟩ := Fin.ext hp1
            rw [heq_p, hv₁.2, hv₂.2]
          · have heq_p : p = ⟨2 * (k' + 1), by omega⟩ := Fin.ext (by dsimp only; have := p.isLt; omega)
            rw [heq_p, hv₁.1, hv₂.1]
      · intro v' _
        refine ⟨extendLast2 v' .zero t (Or.inl rfl), ?_, ?_⟩
        · simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and, extendLast2]
          have hlt1 : ¬ (2 * (k' + 1) < 2 * (k' + 1) - 1) := by omega
          have hlt2 : ¬ (2 * k' + 1 < 2 * (k' + 1) - 1) := by omega
          have hne : 2 * (k' + 1) ≠ 2 * k' + 1 := by omega
          simp only [hlt1, hlt2, ↓reduceDIte, hne, ↓reduceIte, and_self]
        · ext p; simp [dropLast2, extendLast2]
      · intro v hv
        simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hv_eq : v = extendLast2 (dropLast2 v) .zero t (Or.inl rfl) := by
          ext p
          by_cases hp : p.val < 2 * (k' + 1) - 1
          · simp [extendLast2, dropLast2, hp]
          · by_cases hp1 : p.val = 2 * k' + 1
            · have heq_p : p = ⟨2 * k' + 1, by omega⟩ := Fin.ext hp1
              rw [heq_p, hv.2]; simp [extendLast2, show ¬ (2 * k' + 1 < 2 * (k' + 1) - 1) by omega]
            · have heq_p : p = ⟨2 * (k' + 1), by omega⟩ := Fin.ext (by dsimp only; have := p.isLt; omega)
              rw [heq_p, hv.1]
              simp only [extendLast2, show ¬ (2 * (k' + 1) < 2 * (k' + 1) - 1) by omega, ↓reduceDIte,
                show 2 * (k' + 1) ≠ 2 * k' + 1 by omega, ↓reduceIte]
        have hcs : v.coordSum = t.toInt + (dropLast2 v).coordSum := by
          conv_lhs => rw [hv_eq]
          rw [coordSum_extendLast2]
          simp [Tri.toInt, add_comm]
        rw [hcs, qPow_add]
    · refine Finset.sum_bij (fun v _ => dropLast2 v) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [At, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have hbd := (v.bond k' (by omega) (by rw [hv.2]; exact ht)).1
        exact hbd.trans hv.2
      · intro v₁ hv₁ v₂ hv₂ hEq
        simp only [At, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        ext p
        by_cases hp : p.val < 2 * (k' + 1) - 1
        · exact congrArg (fun w : Width3Vec (k' + 1) => w.val ⟨p.val, hp⟩) hEq
        · by_cases hp1 : p.val = 2 * k' + 1
          · have heq_p : p = ⟨2 * k' + 1, by omega⟩ := Fin.ext hp1
            rw [heq_p, hv₁.2, hv₂.2]
          · have heq_p : p = ⟨2 * (k' + 1), by omega⟩ := Fin.ext (by dsimp only; have := p.isLt; omega)
            rw [heq_p, hv₁.1, hv₂.1]
      · intro v' hv'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv'
        refine ⟨extendLast2 v' t t (Or.inr ⟨rfl, hv'⟩), ?_, ?_⟩
        · simp only [At, Finset.mem_filter, Finset.mem_univ, true_and, extendLast2]
          have hlt1 : ¬ (2 * (k' + 1) < 2 * (k' + 1) - 1) := by omega
          have hlt2 : ¬ (2 * k' + 1 < 2 * (k' + 1) - 1) := by omega
          have hne : 2 * (k' + 1) ≠ 2 * k' + 1 := by omega
          simp only [hlt1, hlt2, ↓reduceDIte, hne, ↓reduceIte, and_self]
        · ext p; simp [dropLast2, extendLast2]
      · intro v hv
        simp only [At, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hlast : (dropLast2 v).val ⟨2 * k', by omega⟩ = t := by
          have hbd := (v.bond k' (by omega) (by rw [hv.2]; exact ht)).1
          exact hbd.trans hv.2
        have hv_eq : v = extendLast2 (dropLast2 v) t t (Or.inr ⟨rfl, hlast⟩) := by
          ext p
          by_cases hp : p.val < 2 * (k' + 1) - 1
          · simp [extendLast2, dropLast2, hp]
          · by_cases hp1 : p.val = 2 * k' + 1
            · have heq_p : p = ⟨2 * k' + 1, by omega⟩ := Fin.ext hp1
              rw [heq_p, hv.2]; simp [extendLast2, show ¬ (2 * k' + 1 < 2 * (k' + 1) - 1) by omega]
            · have heq_p : p = ⟨2 * (k' + 1), by omega⟩ := Fin.ext (by dsimp only; have := p.isLt; omega)
              rw [heq_p, hv.1]
              simp only [extendLast2, show ¬ (2 * (k' + 1) < 2 * (k' + 1) - 1) by omega, ↓reduceDIte,
                show 2 * (k' + 1) ≠ 2 * k' + 1 by omega, ↓reduceIte]
        have hcs : v.coordSum = 2 * t.toInt + (dropLast2 v).coordSum := by
          conv_lhs => rw [hv_eq]
          rw [coordSum_extendLast2]
          ring
        rw [hcs, qPow_add]

theorem Spos_succ (k : ℕ) : Spos (k + 1) = qPow 1 * S k + qPow 2 * Spos k :=
  Slast_nonzero_succ .pos (by decide) k

theorem Sneg_succ (k : ℕ) : Sneg (k + 1) = qPow (-1) * S k + qPow (-2) * Sneg k :=
  Slast_nonzero_succ .neg (by decide) k

/-- The `3 × 3` transfer matrix `T` on states `(0, +, -)` (Phase 4 §3.2). -/
def Tmat : Matrix (Fin 3) (Fin 3) LPoly :=
  !![1, 1, 1;
     qPow 1, qPow 1 + qPow 2, qPow 1;
     qPow (-1), qPow (-1), qPow (-1) + qPow (-2)]

/-- State vector `(S0 k, Spos k, Sneg k)`. -/
def stateVec (k : ℕ) : Fin 3 → LPoly := ![S0 k, Spos k, Sneg k]

theorem stateVec_succ (k : ℕ) : stateVec (k + 1) = Tmat.mulVec (stateVec k) := by
  funext i
  fin_cases i
  · change S0 (k + 1) = Tmat.mulVec (stateVec k) 0
    rw [S0_succ, S_eq_split]
    simp only [Tmat, stateVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · change Spos (k + 1) = Tmat.mulVec (stateVec k) 1
    rw [Spos_succ, S_eq_split]
    simp only [Tmat, stateVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · change Sneg (k + 1) = Tmat.mulVec (stateVec k) 2
    rw [Sneg_succ, S_eq_split]
    simp only [Tmat, stateVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring

theorem stateVec_eq_Tmat_pow (k : ℕ) :
    stateVec k = (Tmat ^ k).mulVec ![1, 0, 0] := by
  induction k with
  | zero =>
    funext i; fin_cases i <;> simp [stateVec, S0, Spos, Sneg, Slast]
  | succ k ih =>
    rw [stateVec_succ, ih, pow_succ', Matrix.mulVec_mulVec]

theorem S_eq_Tmat_pow (k : ℕ) : S k = ∑ i : Fin 3, ((Tmat ^ k).mulVec ![1, 0, 0]) i := by
  rw [← stateVec_eq_Tmat_pow, Fin.sum_univ_three, S_eq_split]
  simp [stateVec, add_assoc]

theorem trace_Tmat : Matrix.trace Tmat = blockPoly 2 := by
  rw [Matrix.trace, Fin.sum_univ_three, blockPoly_two, cPoly]
  simp [Tmat]
  ring

theorem det_Tmat : Matrix.det Tmat = 1 := by
  rw [Matrix.det_fin_three]
  simp only [Tmat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h1 : qPow 2 * qPow (-2) = 1 := by rw [← qPow_add]; simp [qPow_zero]
  calc
    1 * (qPow 1 + qPow 2) * (qPow (-1) + qPow (-2)) - 1 * qPow 1 * qPow (-1) -
      1 * qPow 1 * (qPow (-1) + qPow (-2)) + 1 * qPow 1 * qPow (-1) +
      1 * qPow 1 * qPow (-1) - 1 * (qPow 1 + qPow 2) * qPow (-1)
      = qPow 2 * qPow (-2) := by ring
    _ = 1 := h1

/-- Sum of principal `2 × 2` minors of `Tmat` equals `[5] = blockPoly 2`. -/
theorem principalMinors_Tmat :
    (Tmat 0 0 * Tmat 1 1 - Tmat 0 1 * Tmat 1 0) +
    (Tmat 0 0 * Tmat 2 2 - Tmat 0 2 * Tmat 2 0) +
    (Tmat 1 1 * Tmat 2 2 - Tmat 1 2 * Tmat 2 1) = blockPoly 2 := by
  simp only [Tmat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    blockPoly_two, cPoly]
  have h1 : qPow 2 * qPow (-2) = 1 := by rw [← qPow_add]; simp [qPow_zero]
  have h2 : qPow 2 * qPow (-1) = qPow 1 := by rw [← qPow_add]; rfl
  have h3 : qPow 1 * qPow (-2) = qPow (-1) := by rw [← qPow_add]; rfl
  calc
    (1 * (qPow 1 + qPow 2) - 1 * qPow 1) +
      (1 * (qPow (-1) + qPow (-2)) - 1 * qPow (-1)) +
      ((qPow 1 + qPow 2) * (qPow (-1) + qPow (-2)) - qPow 1 * qPow (-1))
      = qPow 2 + qPow (-2) + qPow 2 * qPow (-1) + qPow 1 * qPow (-2) + qPow 2 * qPow (-2) := by ring
    _ = qPow 2 + qPow 1 + qPow (-1) + qPow (-2) + 1 := by rw [h1, h2, h3]; ring

/-! ## Increments `D_k = S_k - S_{k-1}` and Chebyshev-Like Polynomials `V_n(c)` (Theorem 2) -/

/-- Increments `D_0 = 1`, `D_{k+1} = S_{k+1} - S_k`. -/
def D : ℕ → LPoly
  | 0 => 1
  | k + 1 => S (k + 1) - S k

/-- Chebyshev-type sequence `V_0 = 1`, `V_1 = c`, `V_{n+2} = c V_{n+1} - V_n`. -/
def V : ℕ → LPoly
  | 0 => 1
  | 1 => cPoly
  | n + 2 => cPoly * V (n + 1) - V n

theorem D_succ_eq_Spos_add_Sneg (k : ℕ) : D (k + 1) = Spos (k + 1) + Sneg (k + 1) := by
  dsimp only [D]
  rw [S_eq_split (k + 1), S0_succ]
  ring

theorem D_one : D 1 = uPoly := by
  rw [D_succ_eq_Spos_add_Sneg 0, Spos_succ 0, Sneg_succ 0]
  simp [S, Spos, Sneg, Slast, uPoly]

theorem D_two : D 2 = uPoly * cPoly := by
  rw [D_succ_eq_Spos_add_Sneg 1, Spos_succ 1, Sneg_succ 1]
  have hS1 : S 1 = 1 + uPoly := by
    rw [S_eq_split 1, S0_succ 0, Spos_succ 0, Sneg_succ 0]
    simp [S, Spos, Sneg, Slast, uPoly]; ring
  have hSp1 : Spos 1 = qPow 1 := by rw [Spos_succ 0]; simp [S, Spos, Slast]
  have hSn1 : Sneg 1 = qPow (-1) := by rw [Sneg_succ 0]; simp [S, Sneg, Slast]
  rw [hS1, hSp1, hSn1]
  have h1 : qPow 2 * qPow 1 = qPow 3 := (qPow_add 2 1).symm
  have h2 : qPow (-2) * qPow (-1) = qPow (-3) := (qPow_add (-2) (-1)).symm
  have h3 : qPow 1 * qPow 2 = qPow 3 := (qPow_add 1 2).symm
  have h4 : qPow (-1) * qPow (-2) = qPow (-3) := (qPow_add (-1) (-2)).symm
  have h5 : qPow 1 * qPow 1 = qPow 2 := (qPow_add 1 1).symm
  have h6 : qPow (-1) * qPow (-1) = qPow (-2) := (qPow_add (-1) (-1)).symm
  have h7 : qPow 1 * qPow (-1) = 1 := by rw [← qPow_add]; simp [qPow_zero]
  have h8 : qPow 1 * qPow (-2) = qPow (-1) := (qPow_add 1 (-2)).symm
  have h9 : qPow (-1) * qPow 2 = qPow 1 := (qPow_add (-1) 2).symm
  unfold uPoly cPoly
  calc
    qPow 1 * (1 + (qPow 1 + qPow (-1))) + qPow 2 * qPow 1 +
      (qPow (-1) * (1 + (qPow 1 + qPow (-1))) + qPow (-2) * qPow (-1))
      = qPow 1 + qPow 1 * qPow 1 + 2 * (qPow 1 * qPow (-1)) + qPow 2 * qPow 1 +
        qPow (-1) + qPow (-1) * qPow (-1) + qPow (-2) * qPow (-1) := by ring
    _ = qPow 1 + qPow 2 + 2 + qPow 3 + qPow (-1) + qPow (-2) + qPow (-3) := by
        rw [h5, h7, h1, h6, h2]; ring
    _ = qPow 1 * qPow 2 + qPow 1 * qPow 1 + qPow 1 * qPow (-1) + qPow 1 * qPow (-2) +
        qPow (-1) * qPow 2 + qPow (-1) * qPow 1 + qPow (-1) * qPow (-1) + qPow (-1) * qPow (-2) := by
        rw [h3, h5, h7, h8, h9, mul_comm (qPow (-1)) (qPow 1), h7, h6, h4]; ring
    _ = (qPow 1 + qPow (-1)) * (qPow 2 + qPow 1 + qPow (-1) + qPow (-2)) := by ring

/-- **Core Second-Order Recurrence for `D_k` (Phase 4 Theorem 2)**:
for every `k ≥ 1`, `D (k + 2) = cPoly * D (k + 1) - D k`. -/
theorem D_recurrence {k : ℕ} (hk : 1 ≤ k) : D (k + 2) = cPoly * D (k + 1) - D k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [D_succ_eq_Spos_add_Sneg (k' + 2), Spos_succ (k' + 2), Sneg_succ (k' + 2)]
  have hpair : qPow (-2) * Spos (k' + 2) + qPow 2 * Sneg (k' + 2) =
      uPoly * S (k' + 1) + D (k' + 1) := by
    rw [Spos_succ (k' + 1), Sneg_succ (k' + 1), D_succ_eq_Spos_add_Sneg k']
    have h1 : qPow (-2) * qPow 1 = qPow (-1) := (qPow_add (-2) 1).symm
    have h2 : qPow (-2) * qPow 2 = 1 := by rw [← qPow_add]; simp [qPow_zero]
    have h3 : qPow 2 * qPow (-1) = qPow 1 := (qPow_add 2 (-1)).symm
    have h4 : qPow 2 * qPow (-2) = 1 := by rw [← qPow_add]; simp [qPow_zero]
    unfold uPoly
    calc
      qPow (-2) * (qPow 1 * S (k' + 1) + qPow 2 * Spos (k' + 1)) +
        qPow 2 * (qPow (-1) * S (k' + 1) + qPow (-2) * Sneg (k' + 1))
        = (qPow (-2) * qPow 1) * S (k' + 1) + (qPow (-2) * qPow 2) * Spos (k' + 1) +
          (qPow 2 * qPow (-1)) * S (k' + 1) + (qPow 2 * qPow (-2)) * Sneg (k' + 1) := by ring
      _ = (qPow 1 + qPow (-1)) * S (k' + 1) + (Spos (k' + 1) + Sneg (k' + 1)) := by
          rw [h1, h2, h3, h4]; ring
  have hD2 : D (k' + 2) = Spos (k' + 2) + Sneg (k' + 2) := D_succ_eq_Spos_add_Sneg (k' + 1)
  have hD2_def : S (k' + 2) - S (k' + 1) = D (k' + 2) := rfl
  have hc_split : cPoly = uPoly + (qPow 2 + qPow (-2)) := by unfold cPoly uPoly; ring
  calc
    qPow 1 * S (k' + 2) + qPow 2 * Spos (k' + 2) +
      (qPow (-1) * S (k' + 2) + qPow (-2) * Sneg (k' + 2))
      = uPoly * S (k' + 2) + (qPow 2 + qPow (-2)) * (Spos (k' + 2) + Sneg (k' + 2)) -
        (qPow (-2) * Spos (k' + 2) + qPow 2 * Sneg (k' + 2)) := by unfold uPoly; ring
    _ = uPoly * S (k' + 2) + (qPow 2 + qPow (-2)) * D (k' + 2) -
        (uPoly * S (k' + 1) + D (k' + 1)) := by rw [hD2, hpair]
    _ = uPoly * (S (k' + 2) - S (k' + 1)) + (qPow 2 + qPow (-2)) * D (k' + 2) - D (k' + 1) := by ring
    _ = (uPoly + (qPow 2 + qPow (-2))) * D (k' + 2) - D (k' + 1) := by rw [hD2_def]; ring
    _ = cPoly * D (k' + 2) - D (k' + 1) := by rw [hc_split]

/-- **Phase 4 Theorem 2**: Exact formula `D (k + 1) = u * V_k(c)` for every `k : ℕ`. -/
theorem D_eq_uPoly_mul_V (k : ℕ) : D (k + 1) = uPoly * V k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [D_one, V]
    | 1 => simp [D_two, V]
    | n + 2 =>
      rw [D_recurrence (by omega : 1 ≤ n + 1), ih (n + 1) (by omega), ih n (by omega)]
      simp only [V]
      ring

/-- **Phase 4 Theorem 2**: Three-term `[5]` recurrence for `S_k`:
`S (k + 3) = [5] * (S (k + 2) - S (k + 1)) + S k` for all `k : ℕ`. -/
theorem S_recurrence (k : ℕ) : S (k + 3) = blockPoly 2 * (S (k + 2) - S (k + 1)) + S k := by
  have hD := D_recurrence (show 1 ≤ k + 1 by omega)
  simp only [D] at hD
  rw [blockPoly_two]
  calc
    S (k + 3) = S (k + 2) + (S (k + 3) - S (k + 2)) := by ring
    _ = S (k + 2) + (cPoly * (S (k + 2) - S (k + 1)) - (S (k + 1) - S k)) := by rw [hD]
    _ = (cPoly + 1) * (S (k + 2) - S (k + 1)) + S k := by ring

theorem S_one : S 1 = blockPoly 1 := by
  have h1 : S 1 = S 0 + D 1 := by simp [D]
  rw [h1, S, D_one, uPoly, blockPoly_one]
  ring

theorem S_eq_sum_D (k : ℕ) : S k = ∑ i ∈ Finset.range (k + 1), D i := by
  induction k with
  | zero => simp [S, D]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [D]

theorem D_symm (k : ℕ) : IsSymmLP (D k) := by
  cases k with
  | zero =>
    intro s
    change (qPow 0).coeff (-s) = (qPow 0).coeff s
    simp only [coeff_qPow]; split_ifs <;> omega
  | succ k' =>
    intro s
    simp only [D, coeff_sub_LPoly, S_symm (k' + 1) s, S_symm k' s]

/-- **Phase 4 Theorem 2 (Formal Power Series Identity)**:
In `PowerSeries LPoly`,
`(1 - X) * (1 - c X + X²) * (∑_{k≥0} S_k X^k) = (1 - q² X) * (1 - q⁻² X)`. -/
theorem S_powerSeries_identity :
    (1 - PowerSeries.X) * (1 - PowerSeries.C cPoly * PowerSeries.X + PowerSeries.X ^ 2) *
      PowerSeries.mk S =
    (1 - PowerSeries.C (qPow 2) * PowerSeries.X) *
      (1 - PowerSeries.C (qPow (-2)) * PowerSeries.X) := by
  apply PowerSeries.ext
  intro n
  have hlhs_poly : (1 - PowerSeries.X) *
      (1 - PowerSeries.C cPoly * PowerSeries.X + PowerSeries.X ^ 2) =
      1 - PowerSeries.C (blockPoly 2) * PowerSeries.X +
        PowerSeries.C (blockPoly 2) * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by
    rw [blockPoly_two]
    simp only [map_add, map_one]
    ring
  have hrhs_poly : (1 - PowerSeries.C (qPow 2) * PowerSeries.X) *
      (1 - PowerSeries.C (qPow (-2)) * PowerSeries.X) =
      1 - PowerSeries.C (qPow 2 + qPow (-2)) * PowerSeries.X + PowerSeries.X ^ 2 := by
    have h1 : qPow 2 * qPow (-2) = 1 := by rw [← qPow_add]; simp [qPow_zero]
    calc
      (1 - PowerSeries.C (qPow 2) * PowerSeries.X) *
          (1 - PowerSeries.C (qPow (-2)) * PowerSeries.X)
        = 1 - (PowerSeries.C (qPow 2) + PowerSeries.C (qPow (-2))) * PowerSeries.X +
          PowerSeries.C (qPow 2 * qPow (-2)) * PowerSeries.X ^ 2 := by
          simp only [map_mul]; ring
      _ = 1 - PowerSeries.C (qPow 2 + qPow (-2)) * PowerSeries.X + PowerSeries.X ^ 2 := by
          rw [h1, map_one, ← map_add]; ring
  rw [hlhs_poly, hrhs_poly]
  have hCX : ∀ (a : LPoly) (f : PowerSeries LPoly) (m : ℕ),
      PowerSeries.coeff (m + 1) (PowerSeries.C a * PowerSeries.X * f) = a * PowerSeries.coeff m f := by
    intro a f m
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  have hCX2 : ∀ (a : LPoly) (f : PowerSeries LPoly) (m : ℕ),
      PowerSeries.coeff (m + 2) (PowerSeries.C a * PowerSeries.X ^ 2 * f) = a * PowerSeries.coeff m f := by
    intro a f m
    rw [sq, mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul]
  have hX3 : ∀ (f : PowerSeries LPoly) (m : ℕ),
      PowerSeries.coeff (m + 3) (PowerSeries.X ^ 3 * f) = PowerSeries.coeff m f := by
    intro f m
    rw [pow_succ', sq, mul_assoc, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  have hsplit : (1 - PowerSeries.C (blockPoly 2) * PowerSeries.X +
      PowerSeries.C (blockPoly 2) * PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * PowerSeries.mk S =
      PowerSeries.mk S - PowerSeries.C (blockPoly 2) * PowerSeries.X * PowerSeries.mk S +
      PowerSeries.C (blockPoly 2) * PowerSeries.X ^ 2 * PowerSeries.mk S -
      PowerSeries.X ^ 3 * PowerSeries.mk S := by ring
  rw [hsplit]
  have hrhs_coeff : ∀ m : ℕ,
      PowerSeries.coeff m (1 - PowerSeries.C (qPow 2 + qPow (-2)) * PowerSeries.X + PowerSeries.X ^ 2) =
      (if m = 0 then (1 : LPoly) else 0) -
      (if m = 1 then qPow 2 + qPow (-2) else 0) +
      (if m = 2 then 1 else 0) := by
    intro m
    rw [map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  match n with
  | 0 =>
    simp [S, pow_succ]
  | 1 =>
    rw [hrhs_coeff 1]
    simp only [map_sub, map_add, hCX, PowerSeries.coeff_mk]
    have h0a : PowerSeries.coeff 1 (PowerSeries.C (blockPoly 2) * PowerSeries.X ^ 2 * PowerSeries.mk S) = 0 := by
      rw [sq, mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_X_mul, mul_zero]
    have h0b : PowerSeries.coeff 1 (PowerSeries.X ^ 3 * PowerSeries.mk S) = 0 := by
      rw [pow_succ', sq, mul_assoc, mul_assoc, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_X_mul]
    rw [h0a, h0b, S_one, S, blockPoly_one, blockPoly_two, cPoly]
    simp only [show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 by omega, ↓reduceIte]
    ring
  | 2 =>
    rw [hrhs_coeff 2]
    simp only [map_sub, map_add, hCX, hCX2, PowerSeries.coeff_mk]
    have h0b : PowerSeries.coeff 2 (PowerSeries.X ^ 3 * PowerSeries.mk S) = 0 := by
      rw [pow_succ', sq, mul_assoc, mul_assoc, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
    have hS2 : S 2 = S 1 + D 2 := by simp [D]
    rw [h0b, hS2, D_two, S_one, S, blockPoly_one, blockPoly_two]
    simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
    unfold uPoly cPoly
    ring
  | k + 3 =>
    rw [hrhs_coeff (k + 3)]
    simp only [map_sub, map_add, hCX, hCX2, hX3, PowerSeries.coeff_mk]
    have hne0 : k + 3 ≠ 0 := by omega
    have hne1 : k + 3 ≠ 1 := by omega
    have hne2 : k + 3 ≠ 2 := by omega
    simp only [hne0, hne1, hne2, ↓reduceIte, sub_zero, add_zero]
    have hrec := S_recurrence k
    calc
      S (k + 3) - blockPoly 2 * S (k + 2) + blockPoly 2 * S (k + 1) - S k
        = (blockPoly 2 * (S (k + 2) - S (k + 1)) + S k) -
          blockPoly 2 * S (k + 2) + blockPoly 2 * S (k + 1) - S k := by rw [hrec]
      _ = 0 := by ring

/-! ## Exact OEIS A001835 Tiling-Count Recurrence (`q = 1`) -/

/-- Ring homomorphism evaluating `LPoly` at `q = 1` (sum of coefficients). -/
def evalOne : LPoly →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)

theorem evalOne_qPow (n : ℤ) : evalOne (qPow n) = 1 := by
  unfold evalOne qPow
  rw [LaurentPolynomial.eval₂_T]
  simp

theorem evalOne_uPoly : evalOne uPoly = 2 := by
  simp [uPoly, evalOne_qPow]

theorem evalOne_cPoly : evalOne cPoly = 4 := by
  simp [cPoly, evalOne_qPow]

theorem evalOne_blockPoly_two : evalOne (blockPoly 2) = 5 := by
  rw [blockPoly_two, map_add, evalOne_cPoly, map_one]; norm_num

theorem evalOne_S_eq_card {k : ℕ} (hk : 1 ≤ k) :
    evalOne (S k) = (Fintype.card (Tiling (rectBoard 3 (2 * k))) : ℤ) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [S, map_sum]
  have h1 : ∑ v : Width3Vec (k' + 1), evalOne (qPow v.coordSum) =
      (Fintype.card (Width3Vec (k' + 1)) : ℤ) := by
    simp [evalOne_qPow]
  rw [h1, Fintype.card_congr (tilingEquivWidth3Vec (k' + 1))]

/-- Exact OEIS A001835 recurrence for `evalOne (S k)`: `a 0 = 1, a 1 = 3, a (k+2) = 4 a (k+1) - a k`. -/
theorem evalOne_S_recurrence (k : ℕ) :
    evalOne (S (k + 2)) = 4 * evalOne (S (k + 1)) - evalOne (S k) := by
  induction k with
  | zero =>
    have hS0 : evalOne (S 0) = 1 := by simp [S]
    have hS1 : evalOne (S 1) = 3 := by
      rw [S_one, blockPoly_one, map_add, map_add, evalOne_qPow, map_one, evalOne_qPow]; norm_num
    have hS2 : evalOne (S 2) = 11 := by
      have h : S 2 = S 1 + D 2 := by simp [D]
      rw [h, map_add, D_two, map_mul, hS1, evalOne_uPoly, evalOne_cPoly]; norm_num
    change evalOne (S 2) = 4 * evalOne (S 1) - evalOne (S 0)
    omega
  | succ k ih =>
    have h3 := congrArg evalOne (S_recurrence k)
    simp only [map_add, map_mul, map_sub, evalOne_blockPoly_two] at h3
    change evalOne (S (k + 3)) = 4 * evalOne (S (k + 2)) - evalOne (S (k + 1))
    omega

/-- **OEIS A001835 Tiling Count Recurrence on Actual `3 × 2k` Domino Tilings**:
For every `k ≥ 1`, `|Tiling (3 × 2(k+2))| + |Tiling (3 × 2k)| = 4 * |Tiling (3 × 2(k+1))|`. -/
theorem card_tiling_width3_recurrence {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Tiling (rectBoard 3 (2 * (k + 2)))) +
      Fintype.card (Tiling (rectBoard 3 (2 * k))) =
    4 * Fintype.card (Tiling (rectBoard 3 (2 * (k + 1)))) := by
  have h := evalOne_S_recurrence k
  rw [evalOne_S_eq_card (by omega : 1 ≤ k + 2),
      evalOne_S_eq_card (by omega : 1 ≤ k + 1),
      evalOne_S_eq_card hk] at h
  omega

theorem card_tiling_3x2 : Fintype.card (Tiling (rectBoard 3 2)) = 3 := by
  have h := evalOne_S_eq_card (k := 1) (by omega)
  norm_num only at h
  have hS1 : evalOne (S 1) = 3 := by
    rw [S_one, blockPoly_one, map_add, map_add, evalOne_qPow, map_one, evalOne_qPow]; norm_num
  omega

theorem card_tiling_3x4 : Fintype.card (Tiling (rectBoard 3 4)) = 11 := by
  have h := evalOne_S_recurrence 0
  have h0 : evalOne (S 0) = 1 := by simp [S]
  have h1 : evalOne (S 1) = 3 := by
    rw [S_one, blockPoly_one, map_add, map_add, evalOne_qPow, map_one, evalOne_qPow]; norm_num
  have h2 := evalOne_S_eq_card (k := 2) (by omega)
  norm_num only at h2
  change evalOne (S 2) = 4 * evalOne (S 1) - evalOne (S 0) at h
  omega

theorem card_tiling_3x6 : Fintype.card (Tiling (rectBoard 3 6)) = 41 := by
  have h := card_tiling_width3_recurrence (k := 1) (by omega)
  norm_num only at h
  have h2 := card_tiling_3x2
  have h4 := card_tiling_3x4
  omega

theorem card_tiling_3x8 : Fintype.card (Tiling (rectBoard 3 8)) = 153 := by
  have h := card_tiling_width3_recurrence (k := 2) (by omega)
  norm_num only at h
  have h4 := card_tiling_3x4
  have h6 := card_tiling_3x6
  omega

/-! ## Checker's Addition A2: No `3 × 3` Block-Nonnegative Transfer Matrix -/

/-- **Checker's Addition A2**: No `3 × 3` matrix `M` over `LPoly` whose entries are all
nonnegative integer combinations of centred blocks `[2j + 1]` can have trace `[5]` and
principal `2 × 2` minor sum `[5]` (in particular, characteristic polynomial `(t - 1)(t² - c t + 1)`). -/
theorem no_blockNonneg_3x3_matrix (M : Matrix (Fin 3) (Fin 3) LPoly)
    (hnonneg : ∀ i j, IsBlockNonneg (M i j))
    (htrace : Matrix.trace M = blockPoly 2)
    (hminors :
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) +
      (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
      (M 1 1 * M 2 2 - M 1 2 * M 2 1) = blockPoly 2) : False := by
  have hdiag_props : ∀ i : Fin 3,
      (∀ s : ℤ, 0 ≤ (M i i).coeff s) ∧
      (∀ a b : ℕ, a ≤ b → (M i i).coeff (b : ℤ) ≤ (M i i).coeff (a : ℤ)) ∧
      IsSymmLP (M i i) := by
    intro i
    rcases hnonneg i i with ⟨N, m, hm⟩
    rcases symm_and_unimodal_of_blockDecomp hm with ⟨hsym, hnn, hdec⟩
    exact ⟨hnn, hdec, hsym⟩
  have htr_sum : M 0 0 + M 1 1 + M 2 2 = blockPoly 2 := by
    rw [Matrix.trace, Fin.sum_univ_three] at htrace
    exact htrace
  have hc0 : (M 0 0).coeff 0 + (M 1 1).coeff 0 + (M 2 2).coeff 0 = 1 := by
    have h := congrArg (fun f : LPoly => f.coeff 0) htr_sum
    simp only [coeff_add_LPoly, coeff_blockPoly] at h
    norm_num at h
    exact h
  have h0_nn := (hdiag_props 0).1 0
  have h1_nn := (hdiag_props 1).1 0
  have h2_nn := (hdiag_props 2).1 0
  have hzero_of_c0 : ∀ i : Fin 3, (M i i).coeff 0 = 0 → M i i = 0 := by
    intro i h0
    apply LaurentPolynomial.ext
    intro s
    have hnn := (hdiag_props i).1 s
    have hle : (M i i).coeff s ≤ (M i i).coeff 0 := by
      have hsym := (hdiag_props i).2.2
      have hdec := (hdiag_props i).2.1 0 s.natAbs (Nat.zero_le _)
      have heq : (M i i).coeff s = (M i i).coeff (s.natAbs : ℤ) := by
        by_cases hs : 0 ≤ s
        · rw [Int.natAbs_of_nonneg hs]
        · have : (s.natAbs : ℤ) = -s := by omega
          rw [this, hsym s]
      rw [heq]; exact hdec
    change (M i i).coeff s = 0
    omega
  have hdiag_prod_zero : M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 = 0 := by
    have hcases :
        ((M 1 1).coeff 0 = 0 ∧ (M 2 2).coeff 0 = 0) ∨
        ((M 0 0).coeff 0 = 0 ∧ (M 2 2).coeff 0 = 0) ∨
        ((M 0 0).coeff 0 = 0 ∧ (M 1 1).coeff 0 = 0) := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [hzero_of_c0 1 ha, hzero_of_c0 2 hb]; ring
    · rw [hzero_of_c0 0 ha, hzero_of_c0 2 hb]; ring
    · rw [hzero_of_c0 0 ha, hzero_of_c0 1 hb]; ring
  let P : LPoly := M 0 1 * M 1 0 + M 0 2 * M 2 0 + M 1 2 * M 2 1
  have hP_nonneg : IsBlockNonneg P :=
    isBlockNonneg_add
      (isBlockNonneg_add (isBlockNonneg_mul (hnonneg 0 1) (hnonneg 1 0))
                         (isBlockNonneg_mul (hnonneg 0 2) (hnonneg 2 0)))
      (isBlockNonneg_mul (hnonneg 1 2) (hnonneg 2 1))
  have hP_c0 : 0 ≤ P.coeff 0 := by
    rcases hP_nonneg with ⟨N, m, hm⟩
    exact (symm_and_unimodal_of_blockDecomp hm).2.1 0
  have hP_eq : -P = blockPoly 2 := by
    calc
      -P = (M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2) - P := by
          rw [hdiag_prod_zero]; ring
      _ = (M 0 0 * M 1 1 - M 0 1 * M 1 0) +
          (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
          (M 1 1 * M 2 2 - M 1 2 * M 2 1) := by dsimp only [P]; ring
      _ = blockPoly 2 := hminors
  have hcontra := congrArg (fun f : LPoly => f.coeff 0) hP_eq
  rw [coeff_neg_LPoly, coeff_blockPoly] at hcontra
  norm_num at hcontra
  omega

end DominoFlips
