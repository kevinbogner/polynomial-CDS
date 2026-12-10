import FRouting.ApproximateRank

/-!
# Calculus for entrywise approximate rank

The final polynomial step combines finitely many moment approximants with
real coefficients.  This file packages the error and rank bookkeeping for
that operation independently of the particular Chebyshev coefficients.
-/

namespace FRouting

open scoped BigOperators

universe uX uY uJ

variable {X : Type uX} {Y : Type uY} {J : Type uJ}

/-- Matrix rank is subadditive over a field. -/
theorem matrix_rank_add_le [Fintype Y] (A B : Matrix X Y ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  classical
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  refine (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans ?_
  exact Submodule.finrank_add_le_finrank_add_finrank _ _

/-- Scaling a matrix cannot increase its rank. -/
theorem matrix_rank_smul_le [Fintype Y] (c : ℝ) (A : Matrix X Y ℝ) :
    (c • A).rank ≤ A.rank := by
  classical
  have h := Matrix.rank_mul_le_left A (c • (1 : Matrix Y Y ℝ))
  simpa using h

/-- Rank is subadditive for a finite matrix sum. -/
theorem matrix_rank_finset_sum_le [Fintype Y] (s : Finset J)
    (A : J → Matrix X Y ℝ) :
    (∑ j ∈ s, A j).rank ≤ ∑ j ∈ s, (A j).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (matrix_rank_add_le (A j) (∑ i ∈ s, A i)).trans
        (Nat.add_le_add_left ih (A j).rank)

/-- Entrywise errors scale by the absolute value of a real coefficient. -/
theorem EntrywiseClose.smul {η c : ℝ} {M Q : Matrix X Y ℝ}
    (h : EntrywiseClose η M Q) :
    EntrywiseClose (|c| * η) (c • M) (c • Q) := by
  intro x y
  simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h x y) (abs_nonneg c)

/-- Entrywise errors add under finite sums. -/
theorem entrywiseClose_finset_sum (s : Finset J) (η : J → ℝ)
    (M Q : J → Matrix X Y ℝ)
    (hclose : ∀ j ∈ s, EntrywiseClose (η j) (M j) (Q j)) :
    EntrywiseClose (∑ j ∈ s, η j) (∑ j ∈ s, M j) (∑ j ∈ s, Q j) := by
  classical
  intro x y
  simp only [Matrix.sum_apply]
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ j ∈ s, (M j x y - Q j x y)| ≤ ∑ j ∈ s, |M j x y - Q j x y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, η j := by
      exact Finset.sum_le_sum fun j hj => hclose j hj x y

/-- A finite real linear combination of explicit approximants gives the
coefficient-weighted error and the sum-of-ranks bound used in the polynomial
assembly. -/
theorem entrywiseApproxRank_linearCombination_le [Fintype Y]
    (s : Finset J) (c η : J → ℝ) (M Q : J → Matrix X Y ℝ)
    (hclose : ∀ j ∈ s, EntrywiseClose (η j) (M j) (Q j)) :
    entrywiseApproxRank (∑ j ∈ s, |c j| * η j)
        (∑ j ∈ s, c j • M j) ≤
      ∑ j ∈ s, (Q j).rank := by
  classical
  have hscaled : ∀ j ∈ s,
      EntrywiseClose (|c j| * η j) (c j • M j) (c j • Q j) := by
    intro j hj
    exact (hclose j hj).smul
  have hsum := entrywiseClose_finset_sum s (fun j => |c j| * η j)
    (fun j => c j • M j) (fun j => c j • Q j) hscaled
  refine (entrywiseApproxRank_le_rank hsum).trans ?_
  exact (matrix_rank_finset_sum_le s (fun j => c j • Q j)).trans
    (Finset.sum_le_sum fun j _ => matrix_rank_smul_le (c j) (Q j))

end FRouting
