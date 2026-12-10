import Mathlib

/-!
# Rank bounds from separable factorizations

The whole-path argument produces scalar matrices as finite sums of features
that split into a row factor and a column factor.  This file packages the
linear-algebra bookkeeping for those decompositions.  It also proves the
factor-two loss when a complex feature matrix is replaced by its real part.
-/

namespace FRouting

open scoped BigOperators

universe uX uY uK uT

variable {X : Type uX} {Y : Type uY} {K : Type uK} {T : Type uT}

/-- A matrix presented as a product through a finite type `K` has rank at
most `|K|`. -/
theorem matrix_rank_le_card_of_eq_mul {𝕜 : Type*} [Field 𝕜]
    [Fintype Y] [Fintype K]
    (F : Matrix X Y 𝕜) (L : Matrix X K 𝕜) (R : Matrix K Y 𝕜)
    (hF : F = L * R) :
    F.rank ≤ Fintype.card K := by
  rw [hF]
  exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)

/-- A sum of `|K|` row-column products has rank at most `|K|`. -/
theorem matrix_rank_le_card_of_separable {𝕜 : Type*} [Field 𝕜]
    [Fintype Y] [Fintype K]
    (F : Matrix X Y 𝕜) (left : X → K → 𝕜) (right : K → Y → 𝕜)
    (hF : ∀ x y, F x y = ∑ k : K, left x k * right k y) :
    F.rank ≤ Fintype.card K := by
  let L : Matrix X K 𝕜 := fun x k => left x k
  let R : Matrix K Y 𝕜 := fun k y => right k y
  apply matrix_rank_le_card_of_eq_mul F L R
  ext x y
  rw [Matrix.mul_apply]
  exact hF x y

/-- A finite sum of separable features, each of product length `|K|`, has
rank at most `|T| |K|`.  This is the rank estimate used after sampling in
the whole-path argument. -/
theorem matrix_rank_le_card_mul_of_sum_separable {𝕜 : Type*} [Field 𝕜]
    [Fintype Y] [Fintype K] [Fintype T]
    (F : Matrix X Y 𝕜) (left : T → X → K → 𝕜)
    (right : T → K → Y → 𝕜)
    (hF : ∀ x y, F x y = ∑ t : T, ∑ k : K, left t x k * right t k y) :
    F.rank ≤ Fintype.card T * Fintype.card K := by
  have hprod : ∀ x y, F x y =
      ∑ p : T × K, left p.1 x p.2 * right p.1 p.2 y := by
    intro x y
    rw [hF x y]
    exact (Fintype.sum_prod_type
      (f := fun p : T × K => left p.1 x p.2 * right p.1 p.2 y)).symm
  have h := matrix_rank_le_card_of_separable F
    (fun (x : X) (p : T × K) => left p.1 x p.2)
    (fun p : T × K => right p.1 p.2) hprod
  simpa only [Fintype.card_prod] using h

/-- Taking the entrywise real part of a complex matrix of separable length
`|K|` gives a real matrix of rank at most `2|K|`. -/
theorem rank_re_le_two_mul_card_of_complex_separable
    [Fintype Y] [Fintype K]
    (F : Matrix X Y ℂ) (left : X → K → ℂ) (right : K → Y → ℂ)
    (hF : ∀ x y, F x y = ∑ k : K, left x k * right k y) :
    Matrix.rank ((fun x y => (F x y).re) : Matrix X Y ℝ) ≤
      2 * Fintype.card K := by
  let leftReal : X → K × Bool → ℝ := fun x p =>
    if p.2 then (left x p.1).im else (left x p.1).re
  let rightReal : K × Bool → Y → ℝ := fun p y =>
    if p.2 then -(right p.1 y).im else (right p.1 y).re
  have hreal : ∀ x y, (F x y).re =
      ∑ p : K × Bool, leftReal x p * rightReal p y := by
    intro x y
    rw [hF x y, Complex.re_sum]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    simp [leftReal, rightReal, Complex.mul_re]
    ring
  have h := matrix_rank_le_card_of_separable
    ((fun x y => (F x y).re) : Matrix X Y ℝ) leftReal rightReal hreal
  simpa only [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm] using h

/-- Real-part rank bound for a finite sampled sum of complex separable
features. -/
theorem rank_re_le_two_mul_cards_of_sum_complex_separable
    [Fintype Y] [Fintype K] [Fintype T]
    (F : Matrix X Y ℂ) (left : T → X → K → ℂ)
    (right : T → K → Y → ℂ)
    (hF : ∀ x y, F x y = ∑ t : T, ∑ k : K, left t x k * right t k y) :
    Matrix.rank ((fun x y => (F x y).re) : Matrix X Y ℝ) ≤
      2 * (Fintype.card T * Fintype.card K) := by
  have hprod : ∀ x y, F x y =
      ∑ p : T × K, left p.1 x p.2 * right p.1 p.2 y := by
    intro x y
    rw [hF x y]
    exact (Fintype.sum_prod_type
      (f := fun p : T × K => left p.1 x p.2 * right p.1 p.2 y)).symm
  simpa only [Fintype.card_prod] using
    rank_re_le_two_mul_card_of_complex_separable F
      (fun (x : X) (p : T × K) => left p.1 x p.2)
      (fun p : T × K => right p.1 p.2) hprod

end FRouting
