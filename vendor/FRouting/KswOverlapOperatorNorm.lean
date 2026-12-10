import FRouting.DensityMatrix
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Operator norm from density-state overlap

Uniform overlap of two finite-dimensional isometries on every density state
controls their Euclidean operator-norm distance.
-/

namespace FRouting

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

private def pureDensityMatrixTwo (psi : Fin 2 → ℂ)
    (hpsi : star psi ⬝ᵥ psi = 1) : DensityMatrix 2 where
  val := Matrix.vecMulVec psi (star psi)
  posSemidef := Matrix.posSemidef_vecMulVec_self_star psi
  trace_eq_one := by
    rw [Matrix.trace_vecMulVec, dotProduct_comm]
    exact hpsi

private lemma trace_pure_mul (psi : Fin 2 → ℂ)
    (K : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.vecMulVec psi (star psi) * K).trace =
      star psi ⬝ᵥ (K *ᵥ psi) := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm,
    ← Matrix.dotProduct_mulVec]

private lemma inner_mulVec_mulVec {E : Type*} [Fintype E]
    (A B : Matrix E (Fin 2) ℂ) (psi : Fin 2 → ℂ) :
    inner ℂ (WithLp.toLp 2 (A *ᵥ psi)) (WithLp.toLp 2 (B *ᵥ psi)) =
      star psi ⬝ᵥ ((Aᴴ * B) *ᵥ psi) := by
  rw [EuclideanSpace.inner_toLp_toLp, Matrix.star_mulVec, dotProduct_comm,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

private lemma norm_mulVec_sq_of_conjTranspose_mul_one
    {E : Type*} [Fintype E]
    (A : Matrix E (Fin 2) ℂ) (hA : Aᴴ * A = 1)
    (psi : Fin 2 → ℂ) :
    ‖WithLp.toLp 2 (A *ᵥ psi)‖ ^ 2 =
      ‖WithLp.toLp 2 psi‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ,
    inner_mulVec_mulVec, EuclideanSpace.inner_toLp_toLp, hA]
  simp [dotProduct_comm]

/-- If two isometries have real overlap at least `1 - epsilon / 2` on every
density matrix, their induced Euclidean operator-norm distance is at most
`sqrt epsilon`. -/
theorem l2_opNorm_sub_le_sqrt_of_density_overlap
    {E : Type*} [Fintype E] [DecidableEq E]
    (W J : Matrix (Fin 2 × E) (Fin 2) ℂ)
    (hW : Wᴴ * W = 1) (hJ : Jᴴ * J = 1)
    (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (hoverlap : ∀ rho : DensityMatrix 2,
      1 - epsilon / 2 ≤ ((rho.val * (Wᴴ * J)).trace).re) :
    ‖W - J‖ ≤ Real.sqrt epsilon := by
  rw [Matrix.l2_opNorm_def]
  let T := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin 2 × E)
    (n := Fin 2)).trans LinearMap.toContinuousLinearMap (W - J)
  change ‖T‖ ≤ Real.sqrt epsilon
  apply T.opNorm_le_bound (Real.sqrt_nonneg epsilon)
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let y : EuclideanSpace ℂ (Fin 2) := (‖x‖ : ℂ)⁻¹ • x
    let psi : Fin 2 → ℂ := WithLp.ofLp y
    have hyNorm : ‖y‖ = 1 := by
      dsimp only [y]
      rw [norm_smul, norm_inv]
      simp [hxnorm]
    have hpsi : star psi ⬝ᵥ psi = 1 := by
      have hinner := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) y
      rw [EuclideanSpace.inner_eq_star_dotProduct, hyNorm] at hinner
      simpa [psi, dotProduct_comm] using hinner
    have hOverlap := hoverlap (pureDensityMatrixTwo psi hpsi)
    change 1 - epsilon / 2 ≤
      ((Matrix.vecMulVec psi (star psi) * (Wᴴ * J)).trace).re at hOverlap
    rw [trace_pure_mul] at hOverlap
    have hWsq :
        ‖WithLp.toLp 2 (W *ᵥ psi)‖ ^ 2 = 1 := by
      rw [norm_mulVec_sq_of_conjTranspose_mul_one W hW]
      change ‖y‖ ^ 2 = 1
      rw [hyNorm]
      norm_num
    have hJsq :
        ‖WithLp.toLp 2 (J *ᵥ psi)‖ ^ 2 = 1 := by
      rw [norm_mulVec_sq_of_conjTranspose_mul_one J hJ]
      change ‖y‖ ^ 2 = 1
      rw [hyNorm]
      norm_num
    have hTySq : ‖T y‖ ^ 2 ≤ epsilon := by
      change ‖WithLp.toLp 2 ((W - J) *ᵥ psi)‖ ^ 2 ≤ epsilon
      rw [Matrix.sub_mulVec, WithLp.toLp_sub]
      rw [norm_sub_sq (𝕜 := ℂ)]
      rw [inner_mulVec_mulVec]
      rw [hWsq, hJsq]
      let z : ℝ := (star psi ⬝ᵥ ((Wᴴ * J) *ᵥ psi)).re
      change 1 - epsilon / 2 ≤ z at hOverlap
      change 1 - 2 * z + 1 ≤ epsilon
      have hmul : 2 * (1 - epsilon / 2) ≤ 2 * z :=
        mul_le_mul_of_nonneg_left hOverlap (by norm_num)
      calc
        1 - 2 * z + 1 = 2 - 2 * z := by ring
        _ ≤ 2 - 2 * (1 - epsilon / 2) := by
          exact sub_le_sub_left hmul 2
        _ = epsilon := by ring
    have hTy : ‖T y‖ ≤ Real.sqrt epsilon := by
      have hsqrtSq : Real.sqrt epsilon ^ 2 = epsilon :=
        Real.sq_sqrt hepsilon
      nlinarith [norm_nonneg (T y), Real.sqrt_nonneg epsilon]
    have hmap : T y = (‖x‖ : ℂ)⁻¹ • T x := by
      dsimp only [y]
      exact T.map_smul _ _
    have hnormMap : ‖T y‖ = ‖x‖⁻¹ * ‖T x‖ := by
      rw [hmap, norm_smul, norm_inv]
      simp
    calc
      ‖T x‖ = (‖x‖⁻¹ * ‖T x‖) * ‖x‖ := by
        field_simp
      _ = ‖T y‖ * ‖x‖ := by rw [hnormMap]
      _ ≤ Real.sqrt epsilon * ‖x‖ :=
        mul_le_mul_of_nonneg_right hTy (norm_nonneg x)

end FRouting
