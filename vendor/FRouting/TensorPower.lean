import FRouting.MatrixPower

/-!
# Spectral powers in a supplied product eigenbasis

`FRouting.mpow` uses Mathlib's noncanonical `eigenvectorUnitary`.  Consequently,
the eigenbasis selected for a Kronecker product is not definitionally related
to the Kronecker product of the eigenbases selected for its factors.  This file
provides the sound interface needed by the whole-path expansion: spectral
powers relative to supplied positive-semidefinite diagonalizations, together
with a product diagonalization in which powers split exactly.

The extensional equality `mpow (A ⊗ B) z = mpow A z ⊗ mpow B z` is not
asserted here.  It is mathematically basis-independent, but the current
Mathlib spectral API does not expose a functional-calculus uniqueness theorem
that identifies an arbitrary supplied diagonalization with the independently
chosen `eigenvectorUnitary` of the product.  The consumable replacement is
`canonical_kronecker_power_eq_mpow_kronecker`: its left side is a power of the
actual matrix `A ⊗ B` by `power_one`, and its right side consists exactly of
the existing factor powers.
-/

namespace FRouting

open Matrix Complex ComplexOrder
open scoped Kronecker

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {A : Matrix I I ℂ} {B : Matrix J J ℂ}

/-- A supplied unitary diagonalization of a positive-semidefinite matrix.
The nonnegativity field is what makes complex powers multiplicative under
Kronecker products without any branch-cut qualification. -/
structure PSDDiagonalization (A : Matrix I I ℂ) where
  unitary : Matrix.unitaryGroup I ℂ
  eigenvalues : I → ℝ
  eigenvalues_nonneg : ∀ i, 0 ≤ eigenvalues i
  reconstruct :
    A = (unitary : Matrix I I ℂ) *
      Matrix.diagonal (fun i ↦ (eigenvalues i : ℂ)) *
      star (unitary : Matrix I I ℂ)

namespace PSDDiagonalization

/-- The support-convention complex power in a supplied eigenbasis. -/
noncomputable def power (d : PSDDiagonalization A) (z : ℂ) : Matrix I I ℂ :=
  (d.unitary : Matrix I I ℂ) *
    Matrix.diagonal (fun i ↦ if d.eigenvalues i = 0 then 0 else (d.eigenvalues i : ℂ) ^ z) *
    star (d.unitary : Matrix I I ℂ)

/-- The support projection in the supplied eigenbasis. -/
noncomputable def support (d : PSDDiagonalization A) : Matrix I I ℂ :=
  (d.unitary : Matrix I I ℂ) *
    Matrix.diagonal (fun i ↦ if d.eigenvalues i = 0 then (0 : ℂ) else 1) *
    star (d.unitary : Matrix I I ℂ)

/-- Mathlib's spectral choice packaged as supplied diagonalization data. -/
noncomputable def canonical {n : ℕ} {Ω : Matrix (Fin n) (Fin n) ℂ} (hΩ : Ω.PosSemidef) :
    PSDDiagonalization Ω where
  unitary := hΩ.1.eigenvectorUnitary
  eigenvalues := hΩ.1.eigenvalues
  eigenvalues_nonneg := hΩ.eigenvalues_nonneg
  reconstruct := posSemidef_eq_conj_diagonal hΩ

set_option maxRecDepth 1024 in
/-- In the canonical supplied diagonalization, `power` is exactly the existing
`FRouting.mpow`. -/
theorem canonical_power_eq_mpow {n : ℕ} {Ω : Matrix (Fin n) (Fin n) ℂ}
    (hΩ : Ω.PosSemidef) (z : ℂ) :
    (canonical hΩ).power z = mpow hΩ z := by
  rfl

set_option maxRecDepth 1024 in
theorem canonical_support_eq_suppProj {n : ℕ} {Ω : Matrix (Fin n) (Fin n) ℂ}
    (hΩ : Ω.PosSemidef) :
    (canonical hΩ).support = suppProj hΩ := by
  rfl

private theorem unitary_conj_mul (U : Matrix.unitaryGroup I ℂ) (d e : I → ℂ) :
    ((U : Matrix I I ℂ) * Matrix.diagonal d * star (U : Matrix I I ℂ)) *
        ((U : Matrix I I ℂ) * Matrix.diagonal e * star (U : Matrix I I ℂ)) =
      (U : Matrix I I ℂ) * Matrix.diagonal (fun i ↦ d i * e i) *
        star (U : Matrix I I ℂ) := by
  have hU : star (U : Matrix I I ℂ) * (U : Matrix I I ℂ) = 1 :=
    Unitary.star_mul_self_of_mem U.property
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star (U : Matrix I I ℂ)) (U : Matrix I I ℂ), hU,
    Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal d) (Matrix.diagonal e),
    Matrix.diagonal_mul_diagonal]

private theorem unitary_conj_congr (V : Matrix I I ℂ) {d e : I → ℂ}
    (h : ∀ i, d i = e i) :
    V * Matrix.diagonal d * star V = V * Matrix.diagonal e * star V := by
  rw [funext h]

/-- The semigroup law for supplied-basis powers. -/
theorem power_mul_power (d : PSDDiagonalization A) (z w : ℂ) :
    d.power z * d.power w = d.power (z + w) := by
  unfold power
  rw [unitary_conj_mul]
  refine unitary_conj_congr _ fun i ↦ ?_
  by_cases hi : d.eigenvalues i = 0
  · simp [hi]
  · simp only [if_neg hi]
    exact (Complex.cpow_add z w (Complex.ofReal_ne_zero.mpr hi)).symm

/-- The first supplied-basis power reconstructs the original matrix. -/
theorem power_one (d : PSDDiagonalization A) : d.power 1 = A := by
  rw [power]
  refine (unitary_conj_congr _ fun i ↦ ?_).trans d.reconstruct.symm
  by_cases hi : d.eigenvalues i = 0 <;> simp [hi, Complex.cpow_one]

/-- The zeroth supplied-basis power is the supplied support projection. -/
theorem power_zero (d : PSDDiagonalization A) : d.power 0 = d.support := by
  unfold power support
  refine unitary_conj_congr _ fun i ↦ ?_
  by_cases hi : d.eigenvalues i = 0 <;> simp [hi, Complex.cpow_zero]

theorem power_mul_support (d : PSDDiagonalization A) (z : ℂ) :
    d.power z * d.support = d.power z := by
  unfold power support
  rw [unitary_conj_mul]
  refine unitary_conj_congr _ fun i ↦ ?_
  by_cases hi : d.eigenvalues i = 0 <;> simp [hi]

theorem support_mul_power (d : PSDDiagonalization A) (z : ℂ) :
    d.support * d.power z = d.power z := by
  unfold power support
  rw [unitary_conj_mul]
  refine unitary_conj_congr _ fun i ↦ ?_
  by_cases hi : d.eigenvalues i = 0 <;> simp [hi]

private theorem unitary_conj_kronecker
    (U : Matrix.unitaryGroup I ℂ) (V : Matrix.unitaryGroup J ℂ)
    (a : I → ℂ) (b : J → ℂ) :
    ((U : Matrix I I ℂ) * Matrix.diagonal a * star (U : Matrix I I ℂ)) ⊗ₖ
        ((V : Matrix J J ℂ) * Matrix.diagonal b * star (V : Matrix J J ℂ)) =
      ((U : Matrix I I ℂ) ⊗ₖ (V : Matrix J J ℂ)) *
        Matrix.diagonal (fun ij ↦ a ij.1 * b ij.2) *
        star ((U : Matrix I I ℂ) ⊗ₖ (V : Matrix J J ℂ)) := by
  rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
    Matrix.diagonal_kronecker_diagonal]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]

/-- Product diagonalization obtained from supplied diagonalizations of the
two factors.  Its unitary is definitionally the Kronecker product basis and
its eigenvalue at `(i,j)` is the product of the factor eigenvalues. -/
noncomputable def kronecker (dA : PSDDiagonalization A) (dB : PSDDiagonalization B) :
    PSDDiagonalization (A ⊗ₖ B) where
  unitary := ⟨(dA.unitary : Matrix I I ℂ) ⊗ₖ (dB.unitary : Matrix J J ℂ),
    Matrix.kronecker_mem_unitary dA.unitary.property dB.unitary.property⟩
  eigenvalues := fun ij ↦ dA.eigenvalues ij.1 * dB.eigenvalues ij.2
  eigenvalues_nonneg := fun ij ↦ mul_nonneg
    (dA.eigenvalues_nonneg ij.1) (dB.eigenvalues_nonneg ij.2)
  reconstruct := by
    calc
      A ⊗ₖ B =
          ((dA.unitary : Matrix I I ℂ) *
              Matrix.diagonal (fun i ↦ (dA.eigenvalues i : ℂ)) *
              star (dA.unitary : Matrix I I ℂ)) ⊗ₖ
            ((dB.unitary : Matrix J J ℂ) *
              Matrix.diagonal (fun j ↦ (dB.eigenvalues j : ℂ)) *
              star (dB.unitary : Matrix J J ℂ)) :=
        congrArg₂ (fun X Y ↦ X ⊗ₖ Y) dA.reconstruct dB.reconstruct
      _ = _ := by
        simpa only [Complex.ofReal_mul] using
          unitary_conj_kronecker dA.unitary dB.unitary
            (fun i ↦ (dA.eigenvalues i : ℂ)) (fun j ↦ (dB.eigenvalues j : ℂ))

/-- Complex powers split exactly in the supplied product eigenbasis. -/
theorem power_kronecker (dA : PSDDiagonalization A) (dB : PSDDiagonalization B) (z : ℂ) :
    (dA.kronecker dB).power z = dA.power z ⊗ₖ dB.power z := by
  rw [power, power, power, unitary_conj_kronecker]
  refine unitary_conj_congr _ fun ij ↦ ?_
  change
    (if dA.eigenvalues ij.1 * dB.eigenvalues ij.2 = 0 then 0
      else ((dA.eigenvalues ij.1 * dB.eigenvalues ij.2 : ℝ) : ℂ) ^ z) =
      (if dA.eigenvalues ij.1 = 0 then 0 else (dA.eigenvalues ij.1 : ℂ) ^ z) *
        (if dB.eigenvalues ij.2 = 0 then 0 else (dB.eigenvalues ij.2 : ℂ) ^ z)
  by_cases hA0 : dA.eigenvalues ij.1 = 0
  · simp [hA0]
  by_cases hB0 : dB.eigenvalues ij.2 = 0
  · simp [hB0]
  simp only [hA0, hB0, mul_eq_zero, or_false, if_false, Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg
    (dA.eigenvalues_nonneg ij.1) (dB.eigenvalues_nonneg ij.2) z

/-- Support projections split in the supplied product eigenbasis. -/
theorem support_kronecker (dA : PSDDiagonalization A) (dB : PSDDiagonalization B) :
    (dA.kronecker dB).support = dA.support ⊗ₖ dB.support := by
  rw [← power_zero, power_kronecker, power_zero, power_zero]

/-- Consumable bridge to the existing `mpow` interface: choose Mathlib's
canonical diagonalization separately for each factor, then use their supplied
product eigenbasis on the tensor product. -/
theorem canonical_kronecker_power_eq_mpow_kronecker
    {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (z : ℂ) :
    ((canonical hA).kronecker (canonical hB)).power z = mpow hA z ⊗ₖ mpow hB z := by
  rw [power_kronecker, canonical_power_eq_mpow, canonical_power_eq_mpow]

theorem canonical_kronecker_support_eq_suppProj
    {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((canonical hA).kronecker (canonical hB)).support = suppProj hA ⊗ₖ suppProj hB := by
  rw [support_kronecker, canonical_support_eq_suppProj, canonical_support_eq_suppProj]

end PSDDiagonalization

end FRouting
