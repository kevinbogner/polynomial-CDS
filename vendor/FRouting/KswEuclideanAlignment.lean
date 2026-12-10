import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic

/-!
# Euclidean alignment

A finite complex vector has a unit-ball vector whose inner product with it is
the Euclidean norm.  This is the equality case of Cauchy--Schwarz needed in
the KSW specialization.
-/

namespace FRouting

open scoped BigOperators

/-- A finite complex vector can be aligned with a vector in the Euclidean
closed unit ball so that their inner product is its Euclidean norm. -/
theorem exists_closedBall_inner_eq_sqrt_sum_norm_sq
    {E : Type*} [Fintype E] (g : E → ℂ) :
    ∃ eta ∈ Metric.closedBall (0 : EuclideanSpace ℂ E) 1,
      (∑ e, star (g e) * ((EuclideanSpace.equiv E ℂ) eta) e) =
        (Real.sqrt (∑ e, ‖g e‖ ^ 2) : ℂ) := by
  classical
  by_cases hg : g = 0
  · refine ⟨0, by simp, ?_⟩
    simp [hg]
  · let x : EuclideanSpace ℂ E := (EuclideanSpace.equiv E ℂ).symm g
    have hx : x ≠ 0 := by
      intro hxzero
      apply hg
      have := congrArg (EuclideanSpace.equiv E ℂ) hxzero
      simpa [x] using this
    let eta : EuclideanSpace ℂ E := (‖x‖ : ℂ)⁻¹ • x
    refine ⟨eta, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [eta]
      rw [norm_smul]
      rw [norm_inv, Complex.norm_of_nonneg (norm_nonneg x)]
      rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    · have hxnorm : ‖x‖ = Real.sqrt (∑ e, ‖g e‖ ^ 2) := by
        simpa [x] using (EuclideanSpace.norm_eq x)
      have hs : 0 < ∑ e, ‖g e‖ ^ 2 := by
        rw [← Real.sqrt_pos]
        rw [← hxnorm]
        exact norm_pos_iff.mpr hx
      have hsum : (∑ e, star (g e) * g e) =
          ((∑ e, ‖g e‖ ^ 2 : ℝ) : ℂ) := by
        calc
          _ = ∑ e, (‖g e‖ ^ 2 : ℂ) := by
            apply Finset.sum_congr rfl
            intro e _
            simpa [Complex.normSq_eq_norm_sq] using
              (Complex.normSq_eq_conj_mul_self (z := g e)).symm
          _ = ((∑ e, ‖g e‖ ^ 2 : ℝ) : ℂ) := by
            simp
      have hxcoord : (EuclideanSpace.equiv E ℂ) x = g := by
        ext e
        rfl
      simp only [eta, map_smul, Pi.smul_apply, smul_eq_mul, hxcoord]
      calc
        (∑ e, star (g e) * ((‖x‖ : ℂ)⁻¹ * g e)) =
            (‖x‖ : ℂ)⁻¹ * ∑ e, star (g e) * g e := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e _
          ring
        _ = (Real.sqrt (∑ e, ‖g e‖ ^ 2) : ℂ) := by
          rw [hsum, hxnorm]
          have hsqrt : Real.sqrt (∑ e, ‖g e‖ ^ 2) ≠ 0 :=
            (Real.sqrt_pos.mpr hs).ne'
          have hsquare : ((∑ e, ‖g e‖ ^ 2 : ℝ) : ℂ) =
              (Real.sqrt (∑ e, ‖g e‖ ^ 2) : ℂ) ^ 2 := by
            rw [← Complex.ofReal_pow, Real.sq_sqrt hs.le]
          rw [hsquare]
          field_simp [hsqrt]

end FRouting
