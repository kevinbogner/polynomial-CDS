import FRouting.TensorPower

/-!
# Factorization of tensor-product cyclic trace features

This file proves the exact algebraic factorization used after
`eq:cyclic-feature`.  A term records one complex exponent and one observable
on each tensor factor.  An arbitrary list of terms represents the alternating
product
`Omega^z₀ O₀ Omega^z₁ O₁ ...`.

All powers use `PSDDiagonalization.power` in the supplied product eigenbasis.
No equality involving Mathlib's independently chosen canonical eigenbasis for
the product matrix is assumed.
-/

namespace FRouting

open Matrix
open scoped Kronecker

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {A : Matrix I I ℂ} {B : Matrix J J ℂ}

namespace PSDDiagonalization

/-- One alternating cyclic-feature term: an exponent and the two factors of
a Kronecker-product observable. -/
structure TensorCyclicTerm (I J : Type*) where
  exponent : ℂ
  left : Matrix I I ℂ
  right : Matrix J J ℂ

namespace TensorCyclicTerm

/-- The matrix factor contributed on the left subsystem. -/
noncomputable def leftFactor (dA : PSDDiagonalization A) (t : TensorCyclicTerm I J) :
    Matrix I I ℂ :=
  dA.power t.exponent * t.left

/-- The matrix factor contributed on the right subsystem. -/
noncomputable def rightFactor (dB : PSDDiagonalization B) (t : TensorCyclicTerm I J) :
    Matrix J J ℂ :=
  dB.power t.exponent * t.right

/-- The corresponding matrix factor on the product subsystem. -/
noncomputable def productFactor (dA : PSDDiagonalization A) (dB : PSDDiagonalization B)
    (t : TensorCyclicTerm I J) : Matrix (I × J) (I × J) ℂ :=
  (dA.kronecker dB).power t.exponent * (t.left ⊗ₖ t.right)

/-- Each alternating factor itself splits as a Kronecker product. -/
theorem productFactor_eq_kronecker (dA : PSDDiagonalization A) (dB : PSDDiagonalization B)
    (t : TensorCyclicTerm I J) :
    productFactor dA dB t = leftFactor dA t ⊗ₖ rightFactor dB t := by
  rw [productFactor, leftFactor, rightFactor, power_kronecker]
  exact (Matrix.mul_kronecker_mul (dA.power t.exponent) t.left
    (dB.power t.exponent) t.right).symm

end TensorCyclicTerm

/-- Ordered alternating matrix product on the left subsystem. -/
noncomputable def leftCyclicMatrix (dA : PSDDiagonalization A)
    (terms : List (TensorCyclicTerm I J)) : Matrix I I ℂ :=
  (terms.map (TensorCyclicTerm.leftFactor dA)).prod

/-- Ordered alternating matrix product on the right subsystem. -/
noncomputable def rightCyclicMatrix (dB : PSDDiagonalization B)
    (terms : List (TensorCyclicTerm I J)) : Matrix J J ℂ :=
  (terms.map (TensorCyclicTerm.rightFactor dB)).prod

/-- Ordered alternating matrix product in the supplied product eigenbasis. -/
noncomputable def productCyclicMatrix (dA : PSDDiagonalization A)
    (dB : PSDDiagonalization B) (terms : List (TensorCyclicTerm I J)) :
    Matrix (I × J) (I × J) ℂ :=
  (terms.map (TensorCyclicTerm.productFactor dA dB)).prod

/-- An arbitrary ordered product of Kronecker factors is the Kronecker
product of the two ordered factor products. -/
theorem list_prod_kronecker (terms : List (Matrix I I ℂ × Matrix J J ℂ)) :
    (terms.map fun t ↦ t.1 ⊗ₖ t.2).prod =
      (terms.map Prod.fst).prod ⊗ₖ (terms.map Prod.snd).prod := by
  induction terms with
  | nil =>
      simp only [List.map_nil, List.prod_nil]
      exact (Matrix.one_kronecker_one (m := I) (n := J) (α := ℂ)).symm
  | cons t terms ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [ih, ← Matrix.mul_kronecker_mul]

/-- The full alternating product splits exactly. -/
theorem productCyclicMatrix_eq_kronecker (dA : PSDDiagonalization A)
    (dB : PSDDiagonalization B) (terms : List (TensorCyclicTerm I J)) :
    productCyclicMatrix dA dB terms =
      leftCyclicMatrix dA terms ⊗ₖ rightCyclicMatrix dB terms := by
  induction terms with
  | nil =>
      simp only [productCyclicMatrix, leftCyclicMatrix, rightCyclicMatrix, List.map_nil,
        List.prod_nil]
      exact (Matrix.one_kronecker_one (m := I) (n := J) (α := ℂ)).symm
  | cons t terms ih =>
      simp only [productCyclicMatrix, leftCyclicMatrix, rightCyclicMatrix, List.map_cons,
        List.prod_cons] at ih ⊢
      rw [TensorCyclicTerm.productFactor_eq_kronecker, ih, ← Matrix.mul_kronecker_mul]

/-- The scalar cyclic trace feature in the product basis. -/
noncomputable def productCyclicFeature (dA : PSDDiagonalization A)
    (dB : PSDDiagonalization B) (terms : List (TensorCyclicTerm I J)) : ℂ :=
  (productCyclicMatrix dA dB terms).trace

/-- The left scalar cyclic trace feature. -/
noncomputable def leftCyclicFeature (dA : PSDDiagonalization A)
    (terms : List (TensorCyclicTerm I J)) : ℂ :=
  (leftCyclicMatrix dA terms).trace

/-- The right scalar cyclic trace feature. -/
noncomputable def rightCyclicFeature (dB : PSDDiagonalization B)
    (terms : List (TensorCyclicTerm I J)) : ℂ :=
  (rightCyclicMatrix dB terms).trace

/-- Exact factorization of an arbitrary cyclic trace feature. -/
theorem productCyclicFeature_eq_mul (dA : PSDDiagonalization A)
    (dB : PSDDiagonalization B) (terms : List (TensorCyclicTerm I J)) :
    productCyclicFeature dA dB terms =
      leftCyclicFeature dA terms * rightCyclicFeature dB terms := by
  rw [productCyclicFeature, leftCyclicFeature, rightCyclicFeature,
    productCyclicMatrix_eq_kronecker, Matrix.trace_kronecker]

/-- A finite weighted sum of product cyclic matrices is an explicit finite
sum of Kronecker products.  This is the algebraic compatible-product
expansion consumed by rank bounds after the operator sums have been expanded. -/
theorem finset_sum_smul_productCyclicMatrix_eq
    {K : Type*} [DecidableEq K] (s : Finset K) (c : K → ℂ)
    (dA : PSDDiagonalization A) (dB : PSDDiagonalization B)
    (terms : K → List (TensorCyclicTerm I J)) :
    (∑ k ∈ s, c k • productCyclicMatrix dA dB (terms k)) =
      ∑ k ∈ s, (c k • leftCyclicMatrix dA (terms k)) ⊗ₖ
        rightCyclicMatrix dB (terms k) := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [productCyclicMatrix_eq_kronecker]
  exact (Matrix.smul_kronecker (c k) _ _).symm

/-- Scalar form of the finite compatible-product expansion. -/
theorem trace_finset_sum_smul_productCyclicMatrix
    {K : Type*} [DecidableEq K] (s : Finset K) (c : K → ℂ)
    (dA : PSDDiagonalization A) (dB : PSDDiagonalization B)
    (terms : K → List (TensorCyclicTerm I J)) :
    (∑ k ∈ s, c k • productCyclicMatrix dA dB (terms k)).trace =
      ∑ k ∈ s, c k * leftCyclicFeature dA (terms k) *
        rightCyclicFeature dB (terms k) := by
  rw [Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.trace_smul]
  change c k * productCyclicFeature dA dB (terms k) = _
  rw [productCyclicFeature_eq_mul]
  ring

end PSDDiagonalization

end FRouting
