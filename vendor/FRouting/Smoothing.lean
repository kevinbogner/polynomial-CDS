import Mathlib
import FRouting.HermitianHS
import FRouting.LyapunovSupport
import FRouting.PSDTrace

/-!
# Variational smoothing of the SLD statistic

This file assembles the paper's smoothing lemma
from the Hilbert--Schmidt variational principle, the transported Lyapunov
solution, and the trace estimate for an order-bounded trial operator.

The statistic is defined by its variational formula.  This avoids introducing
a Moore--Penrose inverse of a superoperator.  The Lyapunov construction works
directly for positive-semidefinite matrices, including singular ones.
-/

namespace FRouting

open Matrix Set
open scoped ComplexOrder RealInnerProductSpace

variable {n : ℕ}

/-- Hermitian `n × n` complex matrices, regarded as a real inner-product space. -/
abbrev HermitianMatrix (n : ℕ) := selfAdjoint (Matrix (Fin n) (Fin n) ℂ)

/-- Bundle a Hermitian matrix as an element of `HermitianMatrix`. -/
def toHermitian (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    HermitianMatrix n :=
  ⟨A, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    exact hA.eq⟩

@[simp] theorem coe_toHermitian (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    ((toHermitian A hA : HermitianMatrix n) : Matrix (Fin n) (Fin n) ℂ) = A :=
  rfl

/-- One trial value in the variational characterization of half the SLD
statistic. -/
noncomputable def sldTrial (A Δ X : HermitianMatrix n) : ℝ :=
  2 * ⟪Δ, X⟫ -
    ⟪X, lyapMap (A : Matrix (Fin n) (Fin n) ℂ) (coe_isHermitian A) X⟫

/-- Half the SLD statistic, defined as the supremum of its variational trial
values. -/
noncomputable def halfSldVariational (A Δ : HermitianMatrix n) : ℝ :=
  sSup (Set.range fun X : HermitianMatrix n => sldTrial A Δ X)

/-- The SLD statistic in the normalization of the paper. -/
noncomputable def sldVariational (A Δ : HermitianMatrix n) : ℝ :=
  2 * halfSldVariational A Δ

/-- Convex mixing of two Hermitian matrices. -/
noncomputable def hermitianMix (s : ℝ) (A Ω : HermitianMatrix n) : HermitianMatrix n :=
  (1 - s) • A + s • Ω

/-- Scaling of the difference operator under smoothing. -/
noncomputable def hermitianScale (s : ℝ) (Δ : HermitianMatrix n) : HermitianMatrix n :=
  (1 - s) • Δ

@[simp] theorem lyapMap_mix_apply (s : ℝ) (A Ω X : HermitianMatrix n) :
    lyapMap ((hermitianMix s A Ω : HermitianMatrix n) : Matrix (Fin n) (Fin n) ℂ)
        (coe_isHermitian (hermitianMix s A Ω)) X =
      (1 - s) • lyapMap (A : Matrix (Fin n) (Fin n) ℂ) (coe_isHermitian A) X +
        s • lyapMap (Ω : Matrix (Fin n) (Fin n) ℂ) (coe_isHermitian Ω) X := by
  apply Subtype.ext
  change (1 / 2 : ℝ) •
        (((1 - s) • (A : Matrix (Fin n) (Fin n) ℂ) +
              s • (Ω : Matrix (Fin n) (Fin n) ℂ)) *
            (X : Matrix (Fin n) (Fin n) ℂ) +
          (X : Matrix (Fin n) (Fin n) ℂ) *
            ((1 - s) • (A : Matrix (Fin n) (Fin n) ℂ) +
              s • (Ω : Matrix (Fin n) (Fin n) ℂ))) =
      (1 - s) • ((1 / 2 : ℝ) •
          ((A : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ) +
            (X : Matrix (Fin n) (Fin n) ℂ) * (A : Matrix (Fin n) (Fin n) ℂ))) +
        s • ((1 / 2 : ℝ) •
          ((Ω : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ) +
            (X : Matrix (Fin n) (Fin n) ℂ) * (Ω : Matrix (Fin n) (Fin n) ℂ)))
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul]
  module

/-- A smoothed trial value splits into the original trial value and the
quadratic penalty contributed by the smoothing state. -/
theorem sldTrial_mix (s : ℝ) (A Ω Δ X : HermitianMatrix n) :
    sldTrial (hermitianMix s A Ω) (hermitianScale s Δ) X =
      (1 - s) * sldTrial A Δ X -
        s * ⟪X, lyapMap (Ω : Matrix (Fin n) (Fin n) ℂ) (coe_isHermitian Ω) X⟫ := by
  simp only [sldTrial, hermitianScale, lyapMap_mix_apply, inner_smul_left,
    inner_add_right, inner_smul_right, starRingEnd_apply, star_trivial]
  ring

/-- If `Δ = L_A(u)`, the variational set is bounded above by the quadratic
form at `u`. -/
theorem sldTrial_le_quadratic_of_eq (A Δ u X : HermitianMatrix n)
    (hA : ((A : HermitianMatrix n) : Matrix (Fin n) (Fin n) ℂ).PosSemidef)
    (hΔ : Δ = lyapMap (A : Matrix (Fin n) (Fin n) ℂ) (coe_isHermitian A) u) :
    sldTrial A Δ X ≤
      ⟪u, lyapMap (A : Matrix (Fin n) (Fin n) ℂ) (coe_isHermitian A) u⟫ := by
  rw [hΔ]
  exact lyap_trial_le_quadratic (A : Matrix (Fin n) (Fin n) ℂ)
    (coe_isHermitian A) hA u X

/-- Under the same range hypothesis, the variational supremum is attained at
`u` and equals its quadratic form. -/
theorem halfSldVariational_eq_quadratic (A Δ u : HermitianMatrix n)
    (hA : ((A : HermitianMatrix n) : Matrix (Fin n) (Fin n) ℂ).PosSemidef)
    (hΔ : Δ = lyapMap (A : Matrix (Fin n) (Fin n) ℂ) (coe_isHermitian A) u) :
    halfSldVariational A Δ =
      ⟪u, lyapMap (A : Matrix (Fin n) (Fin n) ℂ) (coe_isHermitian A) u⟫ := by
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨X, rfl⟩
    exact sldTrial_le_quadratic_of_eq A Δ u X hA hΔ
  · have hbdd : BddAbove (Set.range fun X : HermitianMatrix n => sldTrial A Δ X) :=
      ⟨⟪u, lyapMap (A : Matrix (Fin n) (Fin n) ℂ) (coe_isHermitian A) u⟫,
        by
          rintro _ ⟨X, rfl⟩
          exact sldTrial_le_quadratic_of_eq A Δ u X hA hΔ⟩
    have hat : sldTrial A Δ u =
        ⟪u, lyapMap (A : Matrix (Fin n) (Fin n) ℂ) (coe_isHermitian A) u⟫ := by
      rw [hΔ, sldTrial]
      exact trial_eq_quadratic_at_argmax
        (lyapMap (A : Matrix (Fin n) (Fin n) ℂ) (coe_isHermitian A)) u
    rw [← hat]
    exact le_csSup hbdd (Set.mem_range_self u)

/-- The upper smoothing inequality for half the variational statistic.  It
only needs a range witness for the original difference operator. -/
theorem halfSldVariational_mix_le (s : ℝ) (A Ω Δ u : HermitianMatrix n)
    (hA : ((A : HermitianMatrix n) : Matrix (Fin n) (Fin n) ℂ).PosSemidef)
    (hΩ : ((Ω : HermitianMatrix n) : Matrix (Fin n) (Fin n) ℂ).PosSemidef)
    (hΔ : Δ = lyapMap (A : Matrix (Fin n) (Fin n) ℂ) (coe_isHermitian A) u)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    halfSldVariational (hermitianMix s A Ω) (hermitianScale s Δ) ≤
      (1 - s) * halfSldVariational A Δ := by
  have hbase := halfSldVariational_eq_quadratic A Δ u hA hΔ
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨X, rfl⟩
  change sldTrial (hermitianMix s A Ω) (hermitianScale s Δ) X ≤
    (1 - s) * halfSldVariational A Δ
  rw [sldTrial_mix]
  have htrial := sldTrial_le_quadratic_of_eq A Δ u X hA hΔ
  have hΩnonneg := inner_lyapMap_self_nonneg
    (Ω : Matrix (Fin n) (Fin n) ℂ) (coe_isHermitian Ω) hΩ X
  rw [hbase]
  nlinarith

/-- The lower smoothing inequality for half the variational statistic.  The
loss is `s · Tr Ω`; density normalization later turns this into `s`. -/
theorem halfSldVariational_mix_lower (s : ℝ) (A Ω Δ u : HermitianMatrix n)
    (hA : ((A : HermitianMatrix n) : Matrix (Fin n) (Fin n) ℂ).PosSemidef)
    (hΩ : ((Ω : HermitianMatrix n) : Matrix (Fin n) (Fin n) ℂ).PosSemidef)
    (hΔ : Δ = lyapMap (A : Matrix (Fin n) (Fin n) ℂ) (coe_isHermitian A) u)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hminus : ((1 : Matrix (Fin n) (Fin n) ℂ) -
      (u : Matrix (Fin n) (Fin n) ℂ)).PosSemidef)
    (hplus : ((1 : Matrix (Fin n) (Fin n) ℂ) +
      (u : Matrix (Fin n) (Fin n) ℂ)).PosSemidef) :
    (1 - s) * halfSldVariational A Δ -
        s * (((Ω : HermitianMatrix n) : Matrix (Fin n) (Fin n) ℂ).trace).re ≤
      halfSldVariational (hermitianMix s A Ω) (hermitianScale s Δ) := by
  have hbase := halfSldVariational_eq_quadratic A Δ u hA hΔ
  have hupper := halfSldVariational_mix_le s A Ω Δ u hA hΩ hΔ hs0 hs1
  have hsmBdd : BddAbove
      (Set.range fun X : HermitianMatrix n =>
        sldTrial (hermitianMix s A Ω) (hermitianScale s Δ) X) := by
    refine ⟨(1 - s) * halfSldVariational A Δ, ?_⟩
    rintro _ ⟨X, rfl⟩
    have hall : sldTrial (hermitianMix s A Ω) (hermitianScale s Δ) X ≤
        (1 - s) * halfSldVariational A Δ := by
      rw [sldTrial_mix]
      have htrial := sldTrial_le_quadratic_of_eq A Δ u X hA hΔ
      have hΩnonneg := inner_lyapMap_self_nonneg
        (Ω : Matrix (Fin n) (Fin n) ℂ) (coe_isHermitian Ω) hΩ X
      rw [hbase]
      nlinarith
    exact hall
  have hu_le : sldTrial (hermitianMix s A Ω) (hermitianScale s Δ) u ≤
      halfSldVariational (hermitianMix s A Ω) (hermitianScale s Δ) :=
    le_csSup hsmBdd (Set.mem_range_self u)
  have htrialAt : sldTrial A Δ u = halfSldVariational A Δ := by
    rw [hbase, hΔ, sldTrial]
    exact trial_eq_quadratic_at_argmax
      (lyapMap (A : Matrix (Fin n) (Fin n) ℂ) (coe_isHermitian A)) u
  have hcycle :
      (Matrix.trace ((u : Matrix (Fin n) (Fin n) ℂ) *
        (Ω : Matrix (Fin n) (Fin n) ℂ) *
        (u : Matrix (Fin n) (Fin n) ℂ))).re =
      (Matrix.trace ((Ω : Matrix (Fin n) (Fin n) ℂ) *
        ((u : Matrix (Fin n) (Fin n) ℂ) *
          (u : Matrix (Fin n) (Fin n) ℂ)))).re := by
    congr 1
    calc
      Matrix.trace ((u : Matrix (Fin n) (Fin n) ℂ) *
          (Ω : Matrix (Fin n) (Fin n) ℂ) *
          (u : Matrix (Fin n) (Fin n) ℂ)) =
          Matrix.trace ((u : Matrix (Fin n) (Fin n) ℂ) *
            ((Ω : Matrix (Fin n) (Fin n) ℂ) *
              (u : Matrix (Fin n) (Fin n) ℂ))) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (((Ω : Matrix (Fin n) (Fin n) ℂ) *
            (u : Matrix (Fin n) (Fin n) ℂ)) *
            (u : Matrix (Fin n) (Fin n) ℂ)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Ω : Matrix (Fin n) (Fin n) ℂ) *
            ((u : Matrix (Fin n) (Fin n) ℂ) *
              (u : Matrix (Fin n) (Fin n) ℂ))) := by rw [Matrix.mul_assoc]
  have hΩquad :
      ⟪u, lyapMap (Ω : Matrix (Fin n) (Fin n) ℂ) (coe_isHermitian Ω) u⟫ ≤
        (((Ω : HermitianMatrix n) : Matrix (Fin n) (Fin n) ℂ).trace).re := by
    rw [inner_lyapMap_self, hcycle]
    exact trace_mul_sq_le_trace hΩ (coe_isHermitian u) hminus hplus
  rw [sldTrial_mix, htrialAt] at hu_le
  nlinarith

private theorem lyapMap_toHermitian_solution {A Δ X : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hΔ : Δ.IsHermitian) (hX : X.IsHermitian)
    (hsolve : A * X + X * A = (2 : ℂ) • Δ) :
    toHermitian Δ hΔ = lyapMap A hA (toHermitian X hX) := by
  apply Subtype.ext
  change Δ = (1 / 2 : ℝ) • (A * X + X * A)
  rw [hsolve]
  ext i j
  simp

/-- The paper's smoothing lemma, with the SLD statistic defined variationally.
This statement includes singular positive-semidefinite reference states. -/
theorem sldVariational_smoothing {A Ω Δ : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hΩ : Ω.PosSemidef) (hΔ : Δ.IsHermitian)
    (hminus : (A - Δ).PosSemidef) (hplus : (A + Δ).PosSemidef)
    (htrace : Ω.trace.re = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * sldVariational (toHermitian A hA.1) (toHermitian Δ hΔ) - 2 * s ≤
        sldVariational
          (hermitianMix s (toHermitian A hA.1) (toHermitian Ω hΩ.1))
          (hermitianScale s (toHermitian Δ hΔ)) ∧
      sldVariational
          (hermitianMix s (toHermitian A hA.1) (toHermitian Ω hΩ.1))
          (hermitianScale s (toHermitian Δ hΔ)) ≤
        (1 - s) * sldVariational (toHermitian A hA.1) (toHermitian Δ hΔ) := by
  obtain ⟨X, hX, hXminus, hXplus, hsolve⟩ :=
    exists_lyapunov_solution_of_posSemidef hA hΔ hminus hplus
  let u : HermitianMatrix n := toHermitian X hX
  have hΔeq : toHermitian Δ hΔ =
      lyapMap A hA.1 u := by
    exact lyapMap_toHermitian_solution hA.1 hΔ hX hsolve
  have hlower := halfSldVariational_mix_lower s
    (toHermitian A hA.1) (toHermitian Ω hΩ.1) (toHermitian Δ hΔ) u
    hA hΩ hΔeq hs0 hs1 hXminus hXplus
  have hupper := halfSldVariational_mix_le s
    (toHermitian A hA.1) (toHermitian Ω hΩ.1) (toHermitian Δ hΔ) u
    hA hΩ hΔeq hs0 hs1
  simp only [sldVariational, coe_toHermitian, htrace] at hlower hupper ⊢
  constructor <;> nlinarith

/-- Positive-definite specialization of `sldVariational_smoothing`. -/
theorem sldVariational_smoothing_posDef {A Ω Δ : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hΩ : Ω.PosSemidef) (hΔ : Δ.IsHermitian)
    (hminus : (A - Δ).PosSemidef) (hplus : (A + Δ).PosSemidef)
    (htrace : Ω.trace.re = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * sldVariational (toHermitian A hA.isHermitian) (toHermitian Δ hΔ) - 2 * s ≤
        sldVariational
          (hermitianMix s (toHermitian A hA.isHermitian) (toHermitian Ω hΩ.1))
          (hermitianScale s (toHermitian Δ hΔ)) ∧
      sldVariational
          (hermitianMix s (toHermitian A hA.isHermitian) (toHermitian Ω hΩ.1))
          (hermitianScale s (toHermitian Δ hΔ)) ≤
        (1 - s) * sldVariational (toHermitian A hA.isHermitian) (toHermitian Δ hΔ) :=
  sldVariational_smoothing hA.posSemidef hΩ hΔ hminus hplus htrace hs0 hs1

end FRouting
