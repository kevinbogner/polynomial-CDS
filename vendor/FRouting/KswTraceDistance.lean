import FRouting.FiniteKrausCorrectnessTransport
import FRouting.FiniteKrausReindex

/-!
# Trace-distance infrastructure for KSW

This file records the elementary full trace-distance bounds and channel
post-processing facts used by the finite-dimensional information-disturbance
proof.
-/

namespace FRouting

open Matrix
open scoped BigOperators ComplexOrder Kronecker

private theorem hermitianTraceNorm_eq_trace_of_posSemidef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    hermitianTraceNorm A hA.1 = A.trace.re := by
  unfold hermitianTraceNorm
  simp_rw [abs_of_nonneg (hA.eigenvalues_nonneg _)]
  calc
    (∑ i, hA.1.eigenvalues i) =
        (∑ i, (hA.1.eigenvalues i : ℂ)).re := by simp
    _ = A.trace.re :=
      congrArg Complex.re hA.1.trace_eq_sum_eigenvalues.symm

/-- The full, unhalved trace distance between density matrices is at most
two. -/
theorem densityTraceDistance_le_two {n : ℕ} (rho sigma : DensityMatrix n) :
    densityTraceDistance rho sigma ≤ 2 := by
  unfold densityTraceDistance
  have htriangle := hermitianTraceNorm_add_le rho.val (-sigma.val)
    rho.posSemidef.1 sigma.posSemidef.1.neg
  calc
    hermitianTraceNorm (rho.val - sigma.val)
        (density_sub_isHermitian rho sigma) ≤
        hermitianTraceNorm rho.val rho.posSemidef.1 +
          hermitianTraceNorm (-sigma.val) sigma.posSemidef.1.neg := by
      simpa only [sub_eq_add_neg] using htriangle
    _ = hermitianTraceNorm rho.val rho.posSemidef.1 +
          hermitianTraceNorm sigma.val sigma.posSemidef.1 := by
      rw [hermitianTraceNorm_neg]
    _ = 2 := by
      rw [hermitianTraceNorm_eq_trace_of_posSemidef rho.val rho.posSemidef,
        hermitianTraceNorm_eq_trace_of_posSemidef sigma.val sigma.posSemidef,
        rho.trace_eq_one, sigma.trace_eq_one]
      norm_num

namespace FiniteKrausChannel

universe uK uL uT

variable {K : Type uK} {L : Type uL} {T : Type uT}
variable [Fintype K] [Fintype L] [Fintype T]

/-- Any two finite Kraus channels are at full diamond error at most two. -/
theorem fullDiamondErrorAtMost_two {n m : ℕ}
    (Phi : FiniteKrausChannel K (Fin n) (Fin m))
    (Psi : FiniteKrausChannel L (Fin n) (Fin m)) :
    FullDiamondErrorAtMost Phi Psi 2 := by
  constructor
  · intro rho
    exact densityTraceDistance_le_two _ _
  · intro referenceDim href rho
    exact densityTraceDistance_le_two _ _

/-- Tensoring a composite channel with an identity reference acts as the
successive tensor extensions. -/
theorem comp_tensor_identity_action {n m p referenceDim : ℕ}
    (Theta : FiniteKrausChannel T (Fin m) (Fin p))
    (Phi : FiniteKrausChannel K (Fin n) (Fin m))
    (M : Matrix (Fin n × Fin referenceDim)
      (Fin n × Fin referenceDim) ℂ) :
    ((Theta.comp Phi).tensor
      (identity : FiniteKrausChannel (Fin 1)
        (Fin referenceDim) (Fin referenceDim))).action M =
      (Theta.tensor
        (identity : FiniteKrausChannel (Fin 1)
          (Fin referenceDim) (Fin referenceDim))).action
        ((Phi.tensor
          (identity : FiniteKrausChannel (Fin 1)
            (Fin referenceDim) (Fin referenceDim))).action M) := by
  ext o o'
  rcases o with ⟨i, r⟩
  rcases o' with ⟨i', r'⟩
  erw [tensor_identity_action_apply, comp_action,
    tensor_identity_action_apply]
  apply congrArg (fun X : Matrix (Fin m) (Fin m) ℂ ↦
    Theta.action X i i')
  ext j j'
  rw [tensor_identity_action_apply]

/-- The tensor extension of a channel, reindexed from product bases to the
standard `Fin` bases used by bundled density matrices. -/
noncomputable def reindexedTensorIdentity {m p : ℕ}
    (Theta : FiniteKrausChannel T (Fin m) (Fin p))
    (referenceDim : ℕ) :
    FiniteKrausChannel ((Fin 1 × (T × Fin 1)) × Fin 1)
      (Fin (m * referenceDim)) (Fin (p * referenceDim)) :=
  (reindex
      (finProdFinEquiv :
        Fin p × Fin referenceDim ≃ Fin (p * referenceDim))).comp
    ((Theta.tensor
      (identity : FiniteKrausChannel (Fin 1)
        (Fin referenceDim) (Fin referenceDim))).comp
      (reindex
        (finProdFinEquiv.symm :
          Fin (m * referenceDim) ≃ Fin m × Fin referenceDim)))

@[simp]
theorem reindexedTensorIdentity_action {m p : ℕ}
    (Theta : FiniteKrausChannel T (Fin m) (Fin p))
    (referenceDim : ℕ)
    (M : Matrix (Fin (m * referenceDim))
      (Fin (m * referenceDim)) ℂ) :
    (reindexedTensorIdentity Theta referenceDim).action M =
      reindexProductMatrix
        ((Theta.tensor
          (identity : FiniteKrausChannel (Fin 1)
            (Fin referenceDim) (Fin referenceDim))).action
          (productMatrixOfReindexed M)) := by
  rw [reindexedTensorIdentity, comp_action, comp_action,
    reindex_action, reindex_action]
  rfl

/-- Reindexed tensor extension agrees with the direct amplified density
action. -/
theorem reindexedTensorIdentity_mapDensity {m p : ℕ}
    (Theta : FiniteKrausChannel T (Fin m) (Fin p))
    (referenceDim : ℕ) (rho : DensityMatrix (m * referenceDim)) :
    (reindexedTensorIdentity Theta referenceDim).mapDensity rho =
      Theta.amplifiedMapDensity referenceDim rho := by
  apply DensityMatrix.ext_val
  rw [mapDensity_val, reindexedTensorIdentity_action,
    amplifiedMapDensity_val]

/-- Amplification respects channel composition after the canonical product
basis reindexing. -/
theorem amplifiedMapDensity_comp {n m p : ℕ}
    (Theta : FiniteKrausChannel T (Fin m) (Fin p))
    (Phi : FiniteKrausChannel K (Fin n) (Fin m))
    (referenceDim : ℕ) (rho : DensityMatrix (n * referenceDim)) :
    (Theta.comp Phi).amplifiedMapDensity referenceDim rho =
      (reindexedTensorIdentity Theta referenceDim).mapDensity
        (Phi.amplifiedMapDensity referenceDim rho) := by
  apply DensityMatrix.ext_val
  rw [amplifiedMapDensity_val, mapDensity_val,
    reindexedTensorIdentity_action, amplifiedMapDensity_val,
    productMatrixOfReindexed_reindexProductMatrix,
    comp_tensor_identity_action]

/-- Full finite-reference diamond error cannot increase under channel
post-processing. -/
theorem fullDiamondErrorAtMost_postcomp {n m p : ℕ}
    (Theta : FiniteKrausChannel T (Fin m) (Fin p))
    (Phi : FiniteKrausChannel K (Fin n) (Fin m))
    (Psi : FiniteKrausChannel L (Fin n) (Fin m)) {epsilon : ℝ}
    (h : FullDiamondErrorAtMost Phi Psi epsilon) :
    FullDiamondErrorAtMost (Theta.comp Phi) (Theta.comp Psi) epsilon := by
  constructor
  · intro rho
    rw [mapDensity_comp, mapDensity_comp]
    exact le_trans
      (Theta.densityTraceDistance_mapDensity_le
        (Phi.mapDensity rho) (Psi.mapDensity rho))
      (h.1 rho)
  · intro referenceDim href rho
    rw [amplifiedMapDensity_comp, amplifiedMapDensity_comp]
    exact le_trans
      (densityTraceDistance_mapDensity_le
          (reindexedTensorIdentity Theta referenceDim)
          (Phi.amplifiedMapDensity referenceDim rho)
          (Psi.amplifiedMapDensity referenceDim rho))
      (h.2 referenceDim href rho)

/-- Full diamond error is extensional in both channel actions. -/
theorem fullDiamondErrorAtMost_congr_action
    {K' : Type*} {L' : Type*} [Fintype K'] [Fintype L']
    {n m : ℕ}
    (Phi : FiniteKrausChannel K (Fin n) (Fin m))
    (Phi' : FiniteKrausChannel K' (Fin n) (Fin m))
    (Psi : FiniteKrausChannel L (Fin n) (Fin m))
    (Psi' : FiniteKrausChannel L' (Fin n) (Fin m))
    {epsilon : ℝ}
    (hPhi : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      Phi'.action M = Phi.action M)
    (hPsi : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      Psi'.action M = Psi.action M)
    (h : FullDiamondErrorAtMost Phi Psi epsilon) :
    FullDiamondErrorAtMost Phi' Psi' epsilon := by
  constructor
  · intro rho
    rw [mapDensity_eq_of_action_eq Phi' Phi hPhi,
      mapDensity_eq_of_action_eq Psi' Psi hPsi]
    exact h.1 rho
  · intro referenceDim href rho
    rw [amplifiedMapDensity_eq_of_action_eq Phi' Phi hPhi,
      amplifiedMapDensity_eq_of_action_eq Psi' Psi hPsi]
    exact h.2 referenceDim href rho

end FiniteKrausChannel

end FRouting
