import FRouting.RankFactorization
import FRouting.TensorCyclicFeature

/-!
# Compatible-product cyclic features and rank

This file packages the compatible product length used in the paper.  A finite
index type `K` witnesses that an input-dependent operator family is a sum of
`|K|` Kronecker products, with the left matrix depending only on the row input
and the right matrix depending only on the column input.

For a finite ordered family of observable factors, the expansion index is the
dependent product of the individual factor index types.  The supplied-basis
power factorization from `TensorPower` and cyclic trace factorization from
`TensorCyclicFeature` then give an explicit separable scalar expansion.  Its
complex matrix rank is at most the product of the factor cardinalities.
-/

namespace FRouting

open Matrix
open scoped BigOperators Kronecker

universe uX uY uI uJ uK

variable {X : Type uX} {Y : Type uY}
variable {I : Type uI} {J : Type uJ}

/-- A concrete witness that `O` has compatible product length at most `|K|`.
The individual Kronecker summands carry no norm bound. -/
structure CompatibleProductExpansion (K : Type uK) [Fintype K]
    (O : X → Y → Matrix (I × J) (I × J) ℂ) where
  left : X → K → Matrix I I ℂ
  right : K → Y → Matrix J J ℂ
  eq_sum : ∀ x y, O x y = ∑ k : K, left x k ⊗ₖ right k y

namespace PSDDiagonalization

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {A : X → Matrix I I ℂ} {B : Y → Matrix J J ℂ}

/-- The ordered tensor cyclic terms selected by one tuple of compatible-product
indices. -/
noncomputable def indexedTensorCyclicTerms {n : ℕ} {K : Fin n → Type*}
    (z : Fin n → ℂ)
    (left : (i : Fin n) → X → K i → Matrix I I ℂ)
    (right : (i : Fin n) → K i → Y → Matrix J J ℂ)
    (x : X) (y : Y) (k : (i : Fin n) → K i) :
    List (TensorCyclicTerm I J) :=
  List.ofFn fun i ↦ ⟨z i, left i x (k i), right i (k i) y⟩

/-- The left cyclic trace selected by one tuple of product indices. -/
noncomputable def indexedLeftCyclicFeature {n : ℕ} {K : Fin n → Type*}
    (dA : (x : X) → PSDDiagonalization (A x)) (z : Fin n → ℂ)
    (left : (i : Fin n) → X → K i → Matrix I I ℂ)
    (x : X) (k : (i : Fin n) → K i) : ℂ :=
  ((List.ofFn fun i ↦ (dA x).power (z i) * left i x (k i)).prod).trace

/-- The right cyclic trace selected by one tuple of product indices. -/
noncomputable def indexedRightCyclicFeature {n : ℕ} {K : Fin n → Type*}
    (dB : (y : Y) → PSDDiagonalization (B y)) (z : Fin n → ℂ)
    (right : (i : Fin n) → K i → Y → Matrix J J ℂ)
    (k : (i : Fin n) → K i) (y : Y) : ℂ :=
  ((List.ofFn fun i ↦ (dB y).power (z i) * right i (k i) y).prod).trace

/-- One fully expanded tensor cyclic trace is the product of its two scalar
cyclic traces. -/
theorem productCyclicFeature_indexed_eq_mul {n : ℕ} {K : Fin n → Type*}
    (dA : (x : X) → PSDDiagonalization (A x))
    (dB : (y : Y) → PSDDiagonalization (B y)) (z : Fin n → ℂ)
    (left : (i : Fin n) → X → K i → Matrix I I ℂ)
    (right : (i : Fin n) → K i → Y → Matrix J J ℂ)
    (x : X) (y : Y) (k : (i : Fin n) → K i) :
    productCyclicFeature (dA x) (dB y)
        (indexedTensorCyclicTerms z left right x y k) =
      indexedLeftCyclicFeature dA z left x k *
        indexedRightCyclicFeature dB z right k y := by
  rw [productCyclicFeature_eq_mul]
  simp only [indexedTensorCyclicTerms, indexedLeftCyclicFeature,
    indexedRightCyclicFeature, leftCyclicFeature, rightCyclicFeature,
    leftCyclicMatrix, rightCyclicMatrix, TensorCyclicTerm.leftFactor,
    TensorCyclicTerm.rightFactor, List.map_ofFn, Function.comp_def]

/-- An explicitly indexed tensor cyclic trace expansion is an explicit
separable scalar expansion. -/
theorem tensorCyclicExpansion_eq_separable {n : ℕ} (K : Fin n → Type*)
    [∀ i, Fintype (K i)]
    (dA : (x : X) → PSDDiagonalization (A x))
    (dB : (y : Y) → PSDDiagonalization (B y)) (z : Fin n → ℂ)
    (left : (i : Fin n) → X → K i → Matrix I I ℂ)
    (right : (i : Fin n) → K i → Y → Matrix J J ℂ)
    (F : Matrix X Y ℂ)
    (hF : ∀ x y, F x y =
      ∑ k : (i : Fin n) → K i,
        productCyclicFeature (dA x) (dB y)
          (indexedTensorCyclicTerms z left right x y k)) :
    ∀ x y, F x y =
      ∑ k : (i : Fin n) → K i,
        indexedLeftCyclicFeature dA z left x k *
          indexedRightCyclicFeature dB z right k y := by
  intro x y
  rw [hF x y]
  apply Finset.sum_congr rfl
  intro k hk
  exact productCyclicFeature_indexed_eq_mul dA dB z left right x y k

/-- Rank bound for an arbitrary finite compatible-product cyclic expansion.
The bound is the product of the index cardinalities, including the empty
product `1` when there are no observable factors. -/
theorem rank_le_prod_card_of_tensorCyclicExpansion {n : ℕ}
    (K : Fin n → Type*) [∀ i, Fintype (K i)] [Fintype Y]
    (dA : (x : X) → PSDDiagonalization (A x))
    (dB : (y : Y) → PSDDiagonalization (B y)) (z : Fin n → ℂ)
    (left : (i : Fin n) → X → K i → Matrix I I ℂ)
    (right : (i : Fin n) → K i → Y → Matrix J J ℂ)
    (F : Matrix X Y ℂ)
    (hF : ∀ x y, F x y =
      ∑ k : (i : Fin n) → K i,
        productCyclicFeature (dA x) (dB y)
          (indexedTensorCyclicTerms z left right x y k)) :
    F.rank ≤ ∏ i : Fin n, Fintype.card (K i) := by
  have hsep := tensorCyclicExpansion_eq_separable K dA dB z left right F hF
  have hrank := matrix_rank_le_card_of_separable F
    (fun x k ↦ indexedLeftCyclicFeature dA z left x k)
    (fun k y ↦ indexedRightCyclicFeature dB z right k y) hsep
  simpa only [Fintype.card_pi] using hrank

end PSDDiagonalization

end FRouting
