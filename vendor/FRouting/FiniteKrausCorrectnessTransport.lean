import FRouting.FiniteDiamondCorrectness

/-!
# Extensional transport of operational channel correctness

Finite Kraus representations with different Kraus-index types can implement
the same channel.  This file proves that equality of their actions on all
system matrices also gives equality after tensoring with an arbitrary finite
identity reference, and therefore transports the operational
entanglement-preserving correctness predicate.
-/

namespace FRouting

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace FiniteKrausChannel

universe uK uL uT uI uO uR

variable {K : Type uK} {L : Type uL} {T : Type uT}
variable [Fintype K] [Fintype L] [Fintype T]

/-- A matrix entry of a channel amplified by the identity is the
corresponding entry of the channel applied to a reference-indexed block. -/
theorem tensor_identity_action_apply
    {I : Type uI} {O : Type uO} {R : Type uR}
    [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R]
    (Phi : FiniteKrausChannel K I O)
    (M : Matrix (I × R) (I × R) ℂ)
    (o o' : O) (r r' : R) :
    ((Phi.tensor
      (identity : FiniteKrausChannel (Fin 1)
        R R)).action M)
        (o, r) (o', r') =
      Phi.action (fun i i' ↦ M (i, r) (i', r')) o o' := by
  erw [action_apply, action_apply, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, tensor_kraus, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  simp_rw [Fintype.sum_prod_type]
  simp [identity, ofIsometry, Matrix.one_apply]
  apply Finset.sum_congr rfl
  intro k _hk
  apply Finset.sum_congr rfl
  intro i' _hi'
  rw [Finset.sum_eq_single r']
  · simp
    exact Or.inl rfl
  · intro s _hs hsr
    simp [Ne.symm hsr]
  · intro hr'
    exact (hr' (Finset.mem_univ _)).elim

/-- Equality of channel actions is stable under amplification by every
finite identity reference. -/
theorem tensor_identity_action_eq_of_action_eq
    {n m referenceDim : ℕ}
    (Phi : FiniteKrausChannel K (Fin n) (Fin m))
    (Psi : FiniteKrausChannel L (Fin n) (Fin m))
    (h : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      Phi.action M = Psi.action M)
    (M : Matrix (Fin n × Fin referenceDim)
      (Fin n × Fin referenceDim) ℂ) :
    (Phi.tensor
      (identity : FiniteKrausChannel (Fin 1)
        (Fin referenceDim) (Fin referenceDim))).action M =
      (Psi.tensor
        (identity : FiniteKrausChannel (Fin 1)
          (Fin referenceDim) (Fin referenceDim))).action M := by
  ext o o'
  rcases o with ⟨i, r⟩
  rcases o' with ⟨i', r'⟩
  rw [tensor_identity_action_apply, tensor_identity_action_apply,
    h (fun j j' ↦ M (j, r) (j', r'))]

/-- Equality on all matrices gives equality of bundled density outputs. -/
theorem mapDensity_eq_of_action_eq
    {n m : ℕ}
    (Phi : FiniteKrausChannel K (Fin n) (Fin m))
    (Psi : FiniteKrausChannel L (Fin n) (Fin m))
    (h : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      Phi.action M = Psi.action M)
    (rho : DensityMatrix n) :
    Phi.mapDensity rho = Psi.mapDensity rho := by
  apply DensityMatrix.ext_val
  exact h rho.val

/-- Equality on all matrices gives equality of every finite-reference
amplified density output. -/
theorem amplifiedMapDensity_eq_of_action_eq
    {n m : ℕ}
    (Phi : FiniteKrausChannel K (Fin n) (Fin m))
    (Psi : FiniteKrausChannel L (Fin n) (Fin m))
    (h : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      Phi.action M = Psi.action M)
    (referenceDim : ℕ) (rho : DensityMatrix (n * referenceDim)) :
    Phi.amplifiedMapDensity referenceDim rho =
      Psi.amplifiedMapDensity referenceDim rho := by
  apply DensityMatrix.ext_val
  simp only [amplifiedMapDensity_val]
  congr 1
  exact tensor_identity_action_eq_of_action_eq Phi Psi h
    (productMatrixOfReindexed rho.val)

/-- The operational entanglement-preserving error predicate depends only on
the two channel actions, not on their chosen Kraus representations. -/
theorem entanglementPreservingErrorAtMost_of_action_eq
    {n m : ℕ}
    (Phi : FiniteKrausChannel K (Fin n) (Fin m))
    (Phi' : FiniteKrausChannel L (Fin n) (Fin m))
    (Psi : FiniteKrausChannel T (Fin n) (Fin m))
    (epsilon : ℝ)
    (hPhi : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      Phi'.action M = Phi.action M)
    (hcorrect : EntanglementPreservingErrorAtMost Phi Psi epsilon) :
    EntanglementPreservingErrorAtMost Phi' Psi epsilon := by
  constructor
  · intro rho
    rw [mapDensity_eq_of_action_eq Phi' Phi hPhi rho]
    exact hcorrect.1 rho
  · intro referenceDim href rho
    rw [amplifiedMapDensity_eq_of_action_eq
      Phi' Phi hPhi referenceDim rho]
    exact hcorrect.2 referenceDim href rho

/-- Full diamond-error correctness likewise depends only on the channel
actions, not on their Kraus representations. -/
theorem fullDiamondErrorAtMost_of_action_eq
    {n m : ℕ}
    (Phi : FiniteKrausChannel K (Fin n) (Fin m))
    (Phi' : FiniteKrausChannel L (Fin n) (Fin m))
    (Psi : FiniteKrausChannel T (Fin n) (Fin m))
    (epsilon : ℝ)
    (hPhi : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      Phi'.action M = Phi.action M)
    (hcorrect : FullDiamondErrorAtMost Phi Psi epsilon) :
    FullDiamondErrorAtMost Phi' Psi epsilon := by
  constructor
  · intro rho
    rw [mapDensity_eq_of_action_eq Phi' Phi hPhi rho]
    exact hcorrect.1 rho
  · intro referenceDim href rho
    rw [amplifiedMapDensity_eq_of_action_eq
      Phi' Phi hPhi referenceDim rho]
    exact hcorrect.2 referenceDim href rho

end FiniteKrausChannel

end FRouting
