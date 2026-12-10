import FRouting.FiniteEntanglementCorrectness

/-!
# Full finite-dimensional diamond-error correctness

For differences of finite-dimensional channels, the paper defines the full,
unhalved diamond-error inequality by testing every density state entangled
with every finite reference.  The predicate below records that inequality
directly, without introducing a redundant real-valued supremum.  A separate
reference-free clause avoids basis coercions between `Fin n` and
`Fin (n * 1)`.

The existing symmetric operational correctness predicate is proved
equivalent.  Its reverse-distance clauses are redundant because full trace
distance is symmetric.
-/

namespace FRouting

namespace FiniteKrausChannel

universe uK uL

variable {K : Type uK} {L : Type uL}
variable [Fintype K] [Fintype L]

/-- Pointwise inequality form of full, unhalved diamond closeness for two
finite Kraus channels. -/
def FullDiamondErrorAtMost {n m : ℕ}
    (Phi : FiniteKrausChannel K (Fin n) (Fin m))
    (Psi : FiniteKrausChannel L (Fin n) (Fin m))
    (epsilon : ℝ) : Prop :=
  (∀ rho : DensityMatrix n,
      densityTraceDistance (Phi.mapDensity rho) (Psi.mapDensity rho) ≤
        epsilon) ∧
    ∀ (referenceDim : ℕ) (_href : 0 < referenceDim)
        (rho : DensityMatrix (n * referenceDim)),
      densityTraceDistance
        (Phi.amplifiedMapDensity referenceDim rho)
        (Psi.amplifiedMapDensity referenceDim rho) ≤ epsilon

/-- The symmetric operational predicate used by the protocol structures is
exactly the paper's full finite-reference diamond-error condition. -/
theorem entanglementPreservingErrorAtMost_iff_fullDiamondErrorAtMost
    {n m : ℕ}
    (Phi : FiniteKrausChannel K (Fin n) (Fin m))
    (Psi : FiniteKrausChannel L (Fin n) (Fin m))
    (epsilon : ℝ) :
    EntanglementPreservingErrorAtMost Phi Psi epsilon ↔
      FullDiamondErrorAtMost Phi Psi epsilon := by
  constructor
  · intro h
    constructor
    · intro rho
      exact (h.1 rho).1
    · intro referenceDim href rho
      exact (h.2 referenceDim href rho).1
  · intro h
    constructor
    · intro rho
      constructor
      · exact h.1 rho
      · rw [densityTraceDistance_comm]
        exact h.1 rho
    · intro referenceDim href rho
      constructor
      · exact h.2 referenceDim href rho
      · rw [densityTraceDistance_comm]
        exact h.2 referenceDim href rho

/-- Forward-use form: a full diamond-error hypothesis supplies the symmetric
operational correctness interface used downstream. -/
theorem entanglementPreservingErrorAtMost_of_fullDiamondErrorAtMost
    {n m : ℕ}
    (Phi : FiniteKrausChannel K (Fin n) (Fin m))
    (Psi : FiniteKrausChannel L (Fin n) (Fin m))
    (epsilon : ℝ)
    (h : FullDiamondErrorAtMost Phi Psi epsilon) :
    EntanglementPreservingErrorAtMost Phi Psi epsilon :=
  (entanglementPreservingErrorAtMost_iff_fullDiamondErrorAtMost
    Phi Psi epsilon).2 h

end FiniteKrausChannel

end FRouting
