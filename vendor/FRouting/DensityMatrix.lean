import FRouting.Smoothing

/-!
# Finite-dimensional density matrices and the SLD statistic

This file provides the matrix-level interface needed by the routing-gap
wrapper.  The trace norm of a Hermitian matrix is defined spectrally as the
sum of the absolute values of its real eigenvalues.
-/

namespace FRouting

open Matrix
open scoped BigOperators ComplexOrder

variable {n : ℕ}

/-- A finite-dimensional density matrix. -/
structure DensityMatrix (n : ℕ) where
  val : Matrix (Fin n) (Fin n) ℂ
  posSemidef : val.PosSemidef
  trace_eq_one : val.trace = 1

instance : Coe (DensityMatrix n) (Matrix (Fin n) (Fin n) ℂ) :=
  ⟨DensityMatrix.val⟩

@[simp] theorem DensityMatrix.coe_val (ρ : DensityMatrix n) :
    ((ρ : Matrix (Fin n) (Fin n) ℂ)) = ρ.val := rfl

/-- Spectral trace norm of a Hermitian matrix. -/
noncomputable def hermitianTraceNorm (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) : ℝ :=
  ∑ i, |hA.eigenvalues i|

theorem hermitianTraceNorm_nonneg (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) :
    0 ≤ hermitianTraceNorm A hA := by
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Hermitian difference of two density matrices. -/
theorem density_sub_isHermitian (ρ σ : DensityMatrix n) :
    (ρ.val - σ.val).IsHermitian :=
  ρ.posSemidef.1.sub σ.posSemidef.1

/-- Full, unhalved trace distance used by the paper. -/
noncomputable def densityTraceDistance (ρ σ : DensityMatrix n) : ℝ :=
  hermitianTraceNorm (ρ.val - σ.val) (density_sub_isHermitian ρ σ)

/-- Average `τ=(ρ+σ)/2`, bundled as a Hermitian matrix. -/
noncomputable def densityAverage (ρ σ : DensityMatrix n) : HermitianMatrix n :=
  toHermitian ((1 / 2 : ℝ) • (ρ.val + σ.val))
    ((ρ.posSemidef.1.add σ.posSemidef.1).smul (by simp))

/-- Half-difference `Δ=(ρ-σ)/2`, bundled as a Hermitian matrix. -/
noncomputable def densityHalfDifference (ρ σ : DensityMatrix n) : HermitianMatrix n :=
  toHermitian ((1 / 2 : ℝ) • (ρ.val - σ.val))
    ((density_sub_isHermitian ρ σ).smul (by simp))

/-- The SLD statistic in the normalization used throughout the paper. -/
noncomputable def densitySldStatistic (ρ σ : DensityMatrix n) : ℝ :=
  sldVariational (densityAverage ρ σ) (densityHalfDifference ρ σ)

theorem densityTraceDistance_nonneg (ρ σ : DensityMatrix n) :
    0 ≤ densityTraceDistance ρ σ :=
  hermitianTraceNorm_nonneg _ _

end FRouting
