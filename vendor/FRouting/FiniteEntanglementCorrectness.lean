import FRouting.BipartiteDensity
import FRouting.FiniteKrausTensor
import FRouting.ProductDensityMatrix
import FRouting.TraceNormKraus

/-!
# Finite entanglement-preserving channel correctness

The routing model requires recovery of the input channel even when its input
is entangled with an arbitrary finite reference.  This file defines that
operational finite-dimensional interface directly on density matrices.  It
does not choose a KSW norm formulation; it supplies the common correctness
language on which either external KSW hypothesis can later be stated.
-/

namespace FRouting

open Matrix
open scoped BigOperators ComplexOrder Kronecker

/-- Density matrices are determined by their matrix value. -/
@[ext]
theorem DensityMatrix.ext_val {n : ℕ} {rho sigma : DensityMatrix n}
    (h : rho.val = sigma.val) : rho = sigma := by
  cases rho with
  | mk rho hpos htrace =>
      cases sigma with
      | mk sigma hpos' htrace' =>
          simp only at h
          subst sigma
          rfl

namespace FiniteKrausChannel

universe uK uL

variable {K : Type uK} [Fintype K]
variable {L : Type uL} [Fintype L]

/-- Apply a channel to one factor of a density matrix while retaining an
arbitrary finite reference system. -/
noncomputable def amplifiedMapDensity {n m : ℕ}
    (Phi : FiniteKrausChannel K (Fin n) (Fin m)) (referenceDim : ℕ)
    (rho : DensityMatrix (n * referenceDim)) :
    DensityMatrix (m * referenceDim) :=
  densityOfProductMatrix
    ((Phi.tensor
      (identity : FiniteKrausChannel (Fin 1)
        (Fin referenceDim) (Fin referenceDim))).action
      (productMatrixOfReindexed rho.val))
    ((Phi.tensor
      (identity : FiniteKrausChannel (Fin 1)
        (Fin referenceDim) (Fin referenceDim))).action_posSemidef
      (posSemidef_productMatrixOfReindexed rho.posSemidef))
    (by
      rw [(Phi.tensor
        (identity : FiniteKrausChannel (Fin 1)
          (Fin referenceDim) (Fin referenceDim))).trace_action,
        trace_productMatrixOfReindexed, rho.trace_eq_one])

@[simp]
theorem amplifiedMapDensity_val {n m : ℕ}
    (Phi : FiniteKrausChannel K (Fin n) (Fin m)) (referenceDim : ℕ)
    (rho : DensityMatrix (n * referenceDim)) :
    (Phi.amplifiedMapDensity referenceDim rho).val =
      reindexProductMatrix
        ((Phi.tensor
          (identity : FiniteKrausChannel (Fin 1)
            (Fin referenceDim) (Fin referenceDim))).action
          (productMatrixOfReindexed rho.val)) := rfl

/-- Symmetric operational finite-reference channel-error condition.  This is
the density-state consequence of full, unhalved diamond closeness used by the
routing proof.  No theorem in this file identifies it with a particular
analytic diamond-norm definition; that bridge remains part of the later KSW
interface decision.  The reference-free clause is recorded explicitly
alongside every positive-dimensional reference, avoiding coercions between
`Fin n` and `Fin (n*1)`.  Both orientations are recorded so downstream lemmas
do not depend on a separate trace-distance symmetry theorem. -/
def EntanglementPreservingErrorAtMost {n m : ℕ}
    (Phi : FiniteKrausChannel K (Fin n) (Fin m))
    (Psi : FiniteKrausChannel L (Fin n) (Fin m))
    (epsilon : ℝ) : Prop :=
  (∀ rho : DensityMatrix n,
      densityTraceDistance (Phi.mapDensity rho) (Psi.mapDensity rho) ≤
          epsilon ∧
        densityTraceDistance (Psi.mapDensity rho) (Phi.mapDensity rho) ≤
          epsilon) ∧
    ∀ (referenceDim : ℕ) (_href : 0 < referenceDim)
        (rho : DensityMatrix (n * referenceDim)),
      densityTraceDistance
          (Phi.amplifiedMapDensity referenceDim rho)
          (Psi.amplifiedMapDensity referenceDim rho) ≤ epsilon ∧
        densityTraceDistance
          (Psi.amplifiedMapDensity referenceDim rho)
          (Phi.amplifiedMapDensity referenceDim rho) ≤ epsilon

/-- Entanglement-preserving correctness implies the corresponding ordinary
state-output estimate in both orientations. -/
theorem mapDensity_distance_le_of_entanglementPreserving
    {n m : ℕ} {Phi : FiniteKrausChannel K (Fin n) (Fin m)}
    {Psi : FiniteKrausChannel L (Fin n) (Fin m)}
    {epsilon : ℝ} (h : EntanglementPreservingErrorAtMost Phi Psi epsilon)
    (rho : DensityMatrix n) :
    densityTraceDistance (Phi.mapDensity rho) (Psi.mapDensity rho) ≤ epsilon ∧
      densityTraceDistance (Psi.mapDensity rho) (Phi.mapDensity rho) ≤
        epsilon := by
  exact h.1 rho

/-- In particular, full entanglement-preserving correctness controls every
computational-basis test state used in the deterministic routing-gap proof. -/
theorem computationalBasis_distance_le_of_entanglementPreserving
    {n m : ℕ} {Phi : FiniteKrausChannel K (Fin n) (Fin m)}
    {Psi : FiniteKrausChannel L (Fin n) (Fin m)}
    {epsilon : ℝ} (h : EntanglementPreservingErrorAtMost Phi Psi epsilon)
    (i : Fin n) :
    densityTraceDistance
        (Phi.mapDensity (computationalBasisDensity i))
        (Psi.mapDensity (computationalBasisDensity i)) ≤ epsilon ∧
      densityTraceDistance
        (Psi.mapDensity (computationalBasisDensity i))
        (Phi.mapDensity (computationalBasisDensity i)) ≤ epsilon :=
  mapDensity_distance_le_of_entanglementPreserving h
    (computationalBasisDensity i)

universe uR

/-- Entanglement-preserving correctness of a recovered qubit channel gives
the two computational-basis estimates used on true routing inputs. -/
theorem qubitBasis_recovery_bounds_of_entanglementPreserving
    {R : Type uR} [Fintype R]
    {m : ℕ} (global : FiniteKrausChannel K (Fin 2) (Fin m))
    (recover : FiniteKrausChannel R (Fin m) (Fin 2))
    (epsilon : ℝ)
    (hcorrect : EntanglementPreservingErrorAtMost
      (recover.comp global)
      (identity : FiniteKrausChannel (Fin 1) (Fin 2) (Fin 2)) epsilon) :
    densityTraceDistance qubitZeroDensity
        (recover.mapDensity (global.mapDensity qubitZeroDensity)) ≤ epsilon ∧
      densityTraceDistance
        (recover.mapDensity (global.mapDensity qubitOneDensity))
        qubitOneDensity ≤ epsilon := by
  have hzero := hcorrect.1 qubitZeroDensity
  have hone := hcorrect.1 qubitOneDensity
  constructor
  · simpa only [mapDensity_comp, identity_mapDensity] using hzero.2
  · simpa only [mapDensity_comp, identity_mapDensity] using hone.1

end FiniteKrausChannel

end FRouting
