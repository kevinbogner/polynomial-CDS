import FRouting.ProtocolSourceDomination
import FRouting.CompatibleOutput

/-!
# Compatible output of local channels on a Schmidt resource

This file derives the paper's compatible-output formula from the concrete
tensor product of two finite Kraus channels.  The shared pure state is
expanded in Schmidt matrix units, and channel linearity gives the common
`d²` row-column expansion.
-/

namespace FRouting

open Matrix
open scoped BigOperators Kronecker

/-- A computational matrix unit. -/
noncomputable def matrixUnit {d : ℕ} (r s : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.single r s 1

/-- Exact matrix-unit expansion of the Schmidt pure-state density matrix. -/
theorem schmidtPureMatrix_eq_sum_matrixUnits_kronecker {d : ℕ}
    (lam : Fin d → ℝ) :
    schmidtPureMatrix lam = ∑ p : SchmidtPair d,
      schmidtCoefficient lam p •
        (matrixUnit p.1 p.2 ⊗ₖ matrixUnit p.1 p.2) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  by_cases hab : a = b <;> by_cases hce : c = e
  · subst b
    subst e
    simp [schmidtPureMatrix, schmidtVector, schmidtCoefficient, matrixUnit,
      Matrix.vecMulVec_apply, Matrix.single_apply, ite_and]
  · simp [schmidtPureMatrix, schmidtVector, schmidtCoefficient, matrixUnit,
      Matrix.vecMulVec_apply, Matrix.single_apply, ite_and, hab, hce,
      Ne.symm hce]
  · simp [schmidtPureMatrix, schmidtVector, schmidtCoefficient, matrixUnit,
      Matrix.vecMulVec_apply, Matrix.single_apply, ite_and, hab, hce,
      Ne.symm hab]
  · simp [schmidtPureMatrix, schmidtVector, schmidtCoefficient, matrixUnit,
      Matrix.vecMulVec_apply, Matrix.single_apply, ite_and, hab, hce,
      Ne.symm hce]

namespace FiniteKrausChannel

universe uK uL uX uY

variable {K : Type uK} [Fintype K]
variable {L : Type uL} [Fintype L]
variable {X : Type uX} {Y : Type uY}

/-- Matrix-unit values of Alice's input-conditioned local channel. -/
noncomputable def schmidtLeftChannelValues {d n : ℕ}
    (Phi : Bool → X → FiniteKrausChannel K (Fin d) (Fin n)) :
    Bool → X → Fin d → Fin d → Matrix (Fin n) (Fin n) ℂ :=
  fun q x r s ↦ (Phi q x).action (matrixUnit r s)

/-- Matrix-unit values of Bob's local channel. -/
noncomputable def schmidtRightChannelValues {d m : ℕ}
    (Psi : Y → FiniteKrausChannel L (Fin d) (Fin m)) :
    Y → Fin d → Fin d → Matrix (Fin m) (Fin m) ℂ :=
  fun y r s ↦ (Psi y).action (matrixUnit r s)

/-- Applying the two local channels to the Schmidt pure state gives exactly
the compatible-output sum used by the paper. -/
theorem tensor_action_schmidtPureMatrix_eq_compatibleOutput {d n m : ℕ}
    (lam : Fin d → ℝ)
    (Phi : Bool → X → FiniteKrausChannel K (Fin d) (Fin n))
    (Psi : Y → FiniteKrausChannel L (Fin d) (Fin m))
    (q : Bool) (x : X) (y : Y) :
    ((Phi q x).tensor (Psi y)).action (schmidtPureMatrix lam) =
      schmidtCompatibleOutput lam
        (schmidtLeftChannelValues Phi) (schmidtRightChannelValues Psi)
        q x y := by
  rw [schmidtPureMatrix_eq_sum_matrixUnits_kronecker]
  rw [map_sum]
  unfold schmidtCompatibleOutput schmidtOutputLeft
  apply Finset.sum_congr rfl
  intro p _hp
  rw [map_smul, tensor_action_kronecker, Matrix.smul_kronecker]
  rfl

/-- Consequently, the average and half-difference of the two concrete
channel outputs have the exact common `d²` compatible expansions. -/
noncomputable def channel_outputs_average_difference_compatible {d n m : ℕ}
    (lam : Fin d → ℝ)
    (Phi : Bool → X → FiniteKrausChannel K (Fin d) (Fin n))
    (Psi : Y → FiniteKrausChannel L (Fin d) (Fin m)) :
    (CompatibleProductExpansion (SchmidtPair d)
      (schmidtCompatibleAverage lam
        (schmidtLeftChannelValues Phi) (schmidtRightChannelValues Psi))) ×
    (CompatibleProductExpansion (SchmidtPair d)
      (schmidtCompatibleDifference lam
        (schmidtLeftChannelValues Phi) (schmidtRightChannelValues Psi))) :=
  ⟨schmidtCompatibleAverageExpansion lam
      (schmidtLeftChannelValues Phi) (schmidtRightChannelValues Psi),
    schmidtCompatibleDifferenceExpansion lam
      (schmidtLeftChannelValues Phi) (schmidtRightChannelValues Psi)⟩

end FiniteKrausChannel

end FRouting
