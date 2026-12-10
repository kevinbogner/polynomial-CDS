import FRouting.FiniteKrausConstant
import FRouting.TraceNormKraus

/-!
# Constant complementary channels

A channel whose action is trace times one prepared matrix remains constant
after arbitrary channel postprocessing.  The output density matrix is
obtained from the composite channel itself, so positivity and normalization
need no separate matrix proof.
-/

namespace FRouting.FiniteKrausChannel

universe uE uK uL

/-- Postprocessing a trace-and-prepare action gives the corresponding
constant channel, up to equality of channel actions. -/
theorem exists_constant_of_action_trace_prepare
    {E : Type uE} {K : Type uK} {L : Type uL}
    [Fintype E] [DecidableEq E] [Fintype K] [Fintype L]
    {b : ℕ}
    (C : FiniteKrausChannel L E (Fin b))
    (Phi : FiniteKrausChannel K (Fin 2) E)
    (tau : Matrix E E ℂ)
    (hPhi : ∀ X, Phi.action X = X.trace • tau) :
    ∃ zeta : DensityMatrix b, ∀ X,
      (C.comp Phi).action X =
        (constant (n := 2) zeta).action X := by
  classical
  let zeta : DensityMatrix b :=
    (C.comp Phi).mapDensity qubitZeroDensity
  refine ⟨zeta, ?_⟩
  intro X
  have hzeta : zeta.val = C.action tau := by
    change (C.comp Phi).action qubitZeroDensity.val = C.action tau
    rw [comp_action, hPhi, qubitZeroDensity.trace_eq_one, one_smul]
  rw [constant_action, hzeta, comp_action, hPhi, action_smul]

end FRouting.FiniteKrausChannel
