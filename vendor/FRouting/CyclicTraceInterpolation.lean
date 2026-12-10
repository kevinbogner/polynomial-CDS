import FRouting.CyclicTraceBound

/-!
# Interpolation for cyclic trace features

This file supplies the holomorphic interpolation layer above the extreme-point
estimate in `CyclicTraceBound`.
-/

namespace FRouting

open Matrix Complex ComplexOrder Set Function
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {Ω : Matrix (Fin n) (Fin n) ℂ}

noncomputable local instance complexModule : Module ℂ ℂ :=
  (inferInstance : NormedSpace ℂ ℂ).toModule

private theorem sum_eigenvalues_eq_one (hΩ : Ω.PosSemidef) (htrace : Ω.trace = 1) :
    ∑ a, hΩ.1.eigenvalues a = 1 := by
  have hsumC : (∑ a, (hΩ.1.eigenvalues a : ℂ)) = 1 :=
    hΩ.1.trace_eq_sum_eigenvalues.symm.trans htrace
  simpa using congrArg Complex.re hsumC

private theorem eigenvalue_le_one (hΩ : Ω.PosSemidef) (htrace : Ω.trace = 1)
    (a : Fin n) : hΩ.1.eigenvalues a ≤ 1 := by
  rw [← sum_eigenvalues_eq_one hΩ htrace]
  exact Finset.single_le_sum (fun i _ => hΩ.eigenvalues_nonneg i) (Finset.mem_univ a)

set_option maxRecDepth 1024 in
/-- Real support powers with nonnegative exponent are contractions when the
base matrix is a density matrix. -/
theorem l2_opNorm_mpow_real_le_one (hΩ : Ω.PosSemidef) (htrace : Ω.trace = 1)
    {h : ℝ} (hh : 0 ≤ h) : ‖mpow hΩ (h : ℂ)‖ ≤ 1 := by
  let U := hΩ.1.eigenvectorUnitary
  let d : Fin n → ℂ := fun a =>
    if hΩ.1.eigenvalues a = 0 then 0 else (hΩ.1.eigenvalues a : ℂ) ^ (h : ℂ)
  change ‖(U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d * star U‖ ≤ 1
  calc
    _ = ‖Matrix.diagonal d‖ := by
      simpa only [Unitary.coe_star] using
        l2_opNorm_unitary_mul_mul_star U (Matrix.diagonal d)
    _ = ‖d‖ := Matrix.l2_opNorm_diagonal d
    _ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro a
      by_cases ha : hΩ.1.eigenvalues a = 0
      · simp [d, ha]
      · rw [show d a = (hΩ.1.eigenvalues a : ℂ) ^ (h : ℂ) by simp [d, ha],
          Complex.norm_cpow_eq_rpow_re_of_pos
            (lt_of_le_of_ne (hΩ.eigenvalues_nonneg a) (Ne.symm ha))]
        simp only [ofReal_re]
        exact Real.rpow_le_one (hΩ.eigenvalues_nonneg a)
          (eigenvalue_le_one hΩ htrace a) hh

/-- A support power is a contraction whenever its exponent has nonnegative
real part. -/
theorem l2_opNorm_mpow_le_one_of_re_nonneg (hΩ : Ω.PosSemidef)
    (htrace : Ω.trace = 1) {z : ℂ} (hz : 0 ≤ z.re) : ‖mpow hΩ z‖ ≤ 1 := by
  have hsplit : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := by
    apply Complex.ext
    · simp
    · simp
  calc
    ‖mpow hΩ z‖ = ‖mpow hΩ (z.re : ℂ) * mpow hΩ ((z.im : ℂ) * Complex.I)‖ := by
      rw [mpow_mul_mpow, hsplit]
    _ ≤ ‖mpow hΩ (z.re : ℂ)‖ * ‖mpow hΩ ((z.im : ℂ) * Complex.I)‖ :=
      norm_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul (l2_opNorm_mpow_real_le_one hΩ htrace hz)
      (l2_opNorm_mpow_imag_le_one hΩ z.im) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The ordinary trace is bounded by dimension times the induced operator
norm.  This deliberately crude estimate is used only to establish boundedness
on the unbounded strip, not in the final dimension-free bound. -/
theorem norm_trace_le_card_mul_l2_opNorm (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.trace‖ ≤ n * ‖A‖ := by
  rw [Matrix.trace]
  calc
    ‖∑ i, A.diag i‖ ≤ ∑ i, ‖A.diag i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖A‖ := by
      exact Finset.sum_le_sum fun i _ => by
        rw [Matrix.diag_apply]
        exact norm_entry_le_l2_opNorm A i i
    _ = n * ‖A‖ := by simp [nsmul_eq_mul]

/-- Entrywise spectral formula for `mpow`. -/
private theorem mpow_apply (hΩ : Ω.PosSemidef) (z : ℂ) (i j : Fin n) :
    mpow hΩ z i j =
      ∑ a, (hΩ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i a *
        (if hΩ.1.eigenvalues a = 0 then 0 else (hΩ.1.eigenvalues a : ℂ) ^ z) *
        star (hΩ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) a j := by
  unfold mpow
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_diagonal]

/- Every entry of a complex support power depends holomorphically on its
exponent.  This componentwise form avoids imposing a particular matrix norm
on the codomain. -/
attribute [-instance] Semiring.toModule instModuleSelf in
@[fun_prop] theorem differentiable_mpow_entry (hΩ : Ω.PosSemidef) (i j : Fin n) :
    Differentiable ℂ fun z => mpow hΩ z i j := by
  simp_rw [mpow_apply]
  let g : Fin n → ℂ → ℂ := fun a z =>
    (hΩ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i a *
      (if hΩ.1.eigenvalues a = 0 then 0 else (hΩ.1.eigenvalues a : ℂ) ^ z) *
      star (hΩ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) a j
  change Differentiable ℂ fun z => ∑ a, g a z
  have hg : ∀ a, Differentiable ℂ (g a) := by
    intro a
    by_cases ha : hΩ.1.eigenvalues a = 0
    · simp [g, ha]
    · simp only [g, ha, if_false]
      have haC : (hΩ.1.eigenvalues a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
      fun_prop (disch := aesop)
  have hsum : Differentiable ℂ (∑ a : Fin n, g a) := by
    apply Differentiable.sum
    intro a _
    exact hg a
  convert hsum using 1
  ext z
  simp

/-- Two-factor cyclic feature with complementary complex exponents. -/
noncomputable def twoExponentFeature (hΩ : Ω.PosSemidef) (t₀ t₁ : ℝ)
    (O₀ O₁ : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : ℂ :=
  (mpow hΩ (z + (t₀ : ℂ) * Complex.I) * O₀ *
      mpow hΩ (1 - z + (t₁ : ℂ) * Complex.I) * O₁).trace

/- The two-factor feature is entire. -/
attribute [-instance] Semiring.toModule instModuleSelf in
theorem differentiable_twoExponentFeature (hΩ : Ω.PosSemidef) (t₀ t₁ : ℝ)
    (O₀ O₁ : Matrix (Fin n) (Fin n) ℂ) :
    Differentiable ℂ (twoExponentFeature hΩ t₀ t₁ O₀ O₁) := by
  unfold twoExponentFeature
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  fun_prop

/-- Uniform bound on the two-factor feature throughout the closed unit strip.
The dimension factor is used only for the boundedness premise of Hadamard's
theorem. -/
theorem norm_twoExponentFeature_le (hΩ : Ω.PosSemidef) (htrace : Ω.trace = 1)
    (t₀ t₁ : ℝ) (O₀ O₁ : Matrix (Fin n) (Fin n) ℂ) {z : ℂ}
    (hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) :
    ‖twoExponentFeature hΩ t₀ t₁ O₀ O₁ z‖ ≤ n * ‖O₀‖ * ‖O₁‖ := by
  have hz0 : 0 ≤ (z + (t₀ : ℂ) * Complex.I).re := by
    simpa [Complex.HadamardThreeLines.verticalClosedStrip] using hz.1
  have hz1 : 0 ≤ (1 - z + (t₁ : ℂ) * Complex.I).re := by
    simp only [sub_re, one_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
      mul_zero, zero_mul, sub_zero]
    simpa using sub_nonneg.mpr hz.2
  let A₀ := mpow hΩ (z + (t₀ : ℂ) * Complex.I)
  let A₁ := mpow hΩ (1 - z + (t₁ : ℂ) * Complex.I)
  have hA₀ : ‖A₀‖ ≤ 1 := l2_opNorm_mpow_le_one_of_re_nonneg hΩ htrace hz0
  have hA₁ : ‖A₁‖ ≤ 1 := l2_opNorm_mpow_le_one_of_re_nonneg hΩ htrace hz1
  have hprod : ‖A₀ * O₀ * A₁ * O₁‖ ≤ ((‖A₀‖ * ‖O₀‖) * ‖A₁‖) * ‖O₁‖ := by
    calc
      _ ≤ ‖A₀ * O₀ * A₁‖ * ‖O₁‖ := norm_mul_le _ _
      _ ≤ (‖A₀ * O₀‖ * ‖A₁‖) * ‖O₁‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg O₁)
      _ ≤ ((‖A₀‖ * ‖O₀‖) * ‖A₁‖) * ‖O₁‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg A₁)) (norm_nonneg O₁)
  calc
    ‖twoExponentFeature hΩ t₀ t₁ O₀ O₁ z‖ = ‖(A₀ * O₀ * A₁ * O₁).trace‖ := rfl
    _ ≤ n * ‖A₀ * O₀ * A₁ * O₁‖ := norm_trace_le_card_mul_l2_opNorm _
    _ ≤ n * (((‖A₀‖ * ‖O₀‖) * ‖A₁‖) * ‖O₁‖) := by
      exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg n)
    _ ≤ n * (((1 : ℝ) * ‖O₀‖) * 1 * ‖O₁‖) := by gcongr
    _ = n * ‖O₀‖ * ‖O₁‖ := by ring

/-- The norm of the two-factor feature is bounded above on the closed unit
strip. -/
theorem twoExponentFeature_bddAbove (hΩ : Ω.PosSemidef) (htrace : Ω.trace = 1)
    (t₀ t₁ : ℝ) (O₀ O₁ : Matrix (Fin n) (Fin n) ℂ) :
    BddAbove ((norm ∘ twoExponentFeature hΩ t₀ t₁ O₀ O₁) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  rw [bddAbove_def]
  refine ⟨n * ‖O₀‖ * ‖O₁‖, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  exact norm_twoExponentFeature_le hΩ htrace t₀ t₁ O₀ O₁ hz

/-- Exact dimension-free bound on the right boundary of the unit strip. -/
theorem twoExponentFeature_boundary_one (hΩ : Ω.PosSemidef) (htrace : Ω.trace = 1)
    (t₀ t₁ : ℝ) (O₀ O₁ : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (hz : z ∈ Complex.re ⁻¹' ({1} : Set ℝ)) :
    ‖twoExponentFeature hΩ t₀ t₁ O₀ O₁ z‖ ≤ ‖O₀‖ * ‖O₁‖ := by
  have hzre : z.re = 1 := hz
  have harg₀ : z + (t₀ : ℂ) * Complex.I =
      1 + ((z.im + t₀ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hzre]
    · simp [add_comm]
  have harg₁ : 1 - z + (t₁ : ℂ) * Complex.I =
      ((t₁ - z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hzre]
    · simp
      ring
  unfold twoExponentFeature
  rw [harg₀, harg₁]
  simpa [imaginaryFactor, Matrix.mul_assoc]
    using cyclic_trace_extreme_point_bound hΩ htrace (z.im + t₀) O₀
      [(t₁ - z.im, O₁)]

/-- Exact dimension-free bound on the left boundary of the unit strip.  The
proof cyclically rotates the trace, which is the induction mechanism for the
general simplex theorem. -/
theorem twoExponentFeature_boundary_zero (hΩ : Ω.PosSemidef) (htrace : Ω.trace = 1)
    (t₀ t₁ : ℝ) (O₀ O₁ : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (hz : z ∈ Complex.re ⁻¹' ({0} : Set ℝ)) :
    ‖twoExponentFeature hΩ t₀ t₁ O₀ O₁ z‖ ≤ ‖O₀‖ * ‖O₁‖ := by
  have hzre : z.re = 0 := hz
  have harg₀ : z + (t₀ : ℂ) * Complex.I =
      ((z.im + t₀ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hzre]
    · simp [add_comm]
  have harg₁ : 1 - z + (t₁ : ℂ) * Complex.I =
      1 + ((t₁ - z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hzre]
    · simp
      ring
  unfold twoExponentFeature
  rw [harg₀, harg₁]
  have hcycle :
      (mpow hΩ (((z.im + t₀ : ℝ) : ℂ) * Complex.I) * O₀ *
          mpow hΩ (1 + ((t₁ - z.im : ℝ) : ℂ) * Complex.I) * O₁).trace =
        (mpow hΩ (1 + ((t₁ - z.im : ℝ) : ℂ) * Complex.I) * O₁ *
          mpow hΩ (((z.im + t₀ : ℝ) : ℂ) * Complex.I) * O₀).trace := by
    calc
      _ = ((mpow hΩ (((z.im + t₀ : ℝ) : ℂ) * Complex.I) * O₀) *
          (mpow hΩ (1 + ((t₁ - z.im : ℝ) : ℂ) * Complex.I) * O₁)).trace := by
            rw [Matrix.mul_assoc]
      _ = ((mpow hΩ (1 + ((t₁ - z.im : ℝ) : ℂ) * Complex.I) * O₁) *
          (mpow hΩ (((z.im + t₀ : ℝ) : ℂ) * Complex.I) * O₀)).trace :=
            Matrix.trace_mul_comm _ _
      _ = _ := by rw [← Matrix.mul_assoc]
  rw [hcycle]
  simpa [imaginaryFactor, Matrix.mul_assoc, mul_comm]
    using cyclic_trace_extreme_point_bound hΩ htrace (t₁ - z.im) O₁
      [(z.im + t₀, O₀)]

private theorem rpow_complement_mul_rpow {c h : ℝ} (hc : 0 ≤ c)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) : c ^ (1 - h) * c ^ h = c := by
  rcases hc.eq_or_lt with rfl | hcpos
  · by_cases h0 : h = 0
    · simp [h0]
    · by_cases h1 : h = 1
      · simp [h1]
      · have hhpos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm h0)
        have hcomp : 0 < 1 - h := sub_pos.mpr (lt_of_le_of_ne hh1 h1)
        rw [Real.zero_rpow hcomp.ne', Real.zero_rpow hhpos.ne', zero_mul]
  · rw [← Real.rpow_add hcpos, sub_add_cancel, Real.rpow_one]

/- Hadamard interpolation closes the complete two-real-exponent case. -/
attribute [-instance] Semiring.toModule instModuleSelf in
theorem two_real_exponent_cyclic_trace_bound
    (hΩ : Ω.PosSemidef) (htrace : Ω.trace = 1)
    (t₀ t₁ : ℝ) (O₀ O₁ : Matrix (Fin n) (Fin n) ℂ)
    {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    ‖twoExponentFeature hΩ t₀ t₁ O₀ O₁ (h : ℂ)‖ ≤ ‖O₀‖ * ‖O₁‖ := by
  let C := ‖O₀‖ * ‖O₁‖
  have hz : (h : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    exact ⟨hh0, hh1⟩
  have hHad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := twoExponentFeature hΩ t₀ t₁ O₀ O₁) (z := (h : ℂ))
    (a := C) (b := C) zero_lt_one hz
    (Differentiable.diffContOnCl (differentiable_twoExponentFeature hΩ t₀ t₁ O₀ O₁))
    (twoExponentFeature_bddAbove hΩ htrace t₀ t₁ O₀ O₁)
    (twoExponentFeature_boundary_zero hΩ htrace t₀ t₁ O₀ O₁)
    (twoExponentFeature_boundary_one hΩ htrace t₀ t₁ O₀ O₁)
  have hInterp :
      ‖twoExponentFeature hΩ t₀ t₁ O₀ O₁ (h : ℂ)‖ ≤ C ^ (1 - h) * C ^ h := by
    simpa [C] using hHad
  exact hInterp.trans_eq (rpow_complement_mul_rpow (mul_nonneg (norm_nonneg O₀)
    (norm_nonneg O₁)) hh0 hh1)

/-- Explicit matrix-product form of the complete two-real-exponent bound. -/
theorem two_real_exponent_cyclic_trace_bound_explicit
    (hΩ : Ω.PosSemidef) (htrace : Ω.trace = 1)
    (t₀ t₁ : ℝ) (O₀ O₁ : Matrix (Fin n) (Fin n) ℂ)
    {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    ‖(mpow hΩ ((h : ℂ) + (t₀ : ℂ) * Complex.I) * O₀ *
        mpow hΩ (1 - (h : ℂ) + (t₁ : ℂ) * Complex.I) * O₁).trace‖ ≤
      ‖O₀‖ * ‖O₁‖ :=
  two_real_exponent_cyclic_trace_bound hΩ htrace t₀ t₁ O₀ O₁ hh0 hh1

end FRouting
