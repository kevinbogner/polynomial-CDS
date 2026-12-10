import Mathlib

/-!
# Positive integral kernel of the inverse Lyapunov map, diagonal case

Formalizes the operator-order fact used in the lower-bound half of Lemma
`lem:smoothing` ("Smoothing bounds") of an earlier version of the
manuscript: on the support of `τ`, the inverse of the Lyapunov map
`L_τ(X) = (τX + Xτ)/2` has a positive integral representation, so
`-τ ≼ Δ ≼ τ` forces `-I ≼ X ≼ I` for `X = L_τ⁺(Δ)`.  Here we treat the
diagonal case, to which that proof reduces in an eigenbasis of `τ`:
`τ = diagonal α` with `α > 0` entrywise, and
`X = L_τ⁻¹(Δ)` has entries `X a b = 2 (α a + α b)⁻¹ Δ a b`.

Contents (`n × n` complex matrices, `A := Matrix.diagonal (α · : ℂ)`,
`X := Matrix.of fun a b => 2 * ((α a : ℂ) + α b)⁻¹ * Δ a b`):

* `FRouting.integrableOn_exp_neg_mul_Ioi`, `FRouting.integral_exp_neg_mul_Ioi`:
  the scalar Gram integral `∫ t in (0,∞), exp (-c t) = c⁻¹` for `c > 0`,
  with its integrability statement.
* `FRouting.cauchyKernel_posSemidef` (T1): the Cauchy kernel
  `(a, b) ↦ (α a + α b)⁻¹` is positive semidefinite.
* `FRouting.cauchySchur_posSemidef` (T2): Schur step, entrywise multiplication
  by `2 (α a + α b)⁻¹` preserves positive semidefiniteness.
* `FRouting.one_sub_lyapunovInv_posSemidef`,
  `FRouting.one_add_lyapunovInv_posSemidef`,
  `FRouting.lyapunovInv_order_bounds` (T3): if `A - Δ` and `A + Δ` are PSD
  then `1 - X` and `1 + X` are PSD.
* `FRouting.lyapunov_map_lyapunovInv` (T4): `A * X + X * A = 2 • Δ`.
* `FRouting.lyapunovInv_isHermitian` (T5): `X` is Hermitian when `Δ` is.
-/

namespace FRouting

open MeasureTheory Set
open scoped ComplexOrder Matrix

variable {n : ℕ} {α : Fin n → ℝ}

/-- Integrability of `exp (-c t)` on `(0, ∞)` for `c > 0`; companion to
`integral_exp_neg_mul_Ioi`. -/
lemma integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Ioi 0) :=
  exp_neg_integrableOn_Ioi 0 hc

/-- The scalar Gram integral: `∫ t in (0,∞), exp (-c t) = c⁻¹` for `c > 0`. -/
lemma integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-c * t) = c⁻¹ := by
  have h := MeasureTheory.integral_comp_mul_left_Ioi (fun s => Real.exp (-s)) 0 hc
  simp only [mul_zero, integral_exp_neg_Ioi, neg_zero, Real.exp_zero, smul_eq_mul,
    mul_one] at h
  simpa only [neg_mul] using h

/-- T1 (Cauchy kernel is PSD): for `α > 0` entrywise, the matrix with entries
`(α a + α b)⁻¹` is positive semidefinite.  Proof via the Gram integral
`(α a + α b)⁻¹ = ∫ t in (0,∞), exp (-α a t) · exp (-α b t)`. -/
theorem cauchyKernel_posSemidef (hα : ∀ a, 0 < α a) :
    Matrix.PosSemidef (Matrix.of fun a b : Fin n => ((α a : ℂ) + (α b : ℂ))⁻¹) := by
  have hK : ∀ u v : Fin n, ((α u : ℂ) + (α v : ℂ))⁻¹
      = ∫ t in Ioi (0 : ℝ), Complex.ofReal (Real.exp (-(α u + α v) * t)) := by
    intro u v
    rw [integral_complex_ofReal, integral_exp_neg_mul_Ioi (add_pos (hα u) (hα v))]
    norm_cast
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [Matrix.of_apply]
    rw [add_comm ((α j : ℂ)) ((α i : ℂ)), ← Complex.ofReal_add, ← Complex.ofReal_inv,
      ← starRingEnd_apply, Complex.conj_ofReal]
  · intro x
    have hInt : ∀ i j : Fin n, IntegrableOn
        (fun t : ℝ => star (x i) * x j * Complex.ofReal (Real.exp (-(α i + α j) * t)))
        (Ioi 0) := fun i j =>
      ((integrableOn_exp_neg_mul_Ioi (add_pos (hα i) (hα j))).ofReal).const_mul _
    have step : ∀ j i : Fin n,
        (star x) i * (Matrix.of fun a b : Fin n => ((α a : ℂ) + (α b : ℂ))⁻¹) i j * x j
          = ∫ t in Ioi (0 : ℝ),
              star (x i) * x j * Complex.ofReal (Real.exp (-(α i + α j) * t)) := by
      intro j i
      simp only [Matrix.of_apply, Pi.star_apply]
      calc star (x i) * ((α i : ℂ) + (α j : ℂ))⁻¹ * x j
          = star (x i) * x j * ((α i : ℂ) + (α j : ℂ))⁻¹ := by ring
        _ = star (x i) * x j
              * ∫ t in Ioi (0 : ℝ), Complex.ofReal (Real.exp (-(α i + α j) * t)) := by
            rw [hK i j]
        _ = ∫ t in Ioi (0 : ℝ),
              star (x i) * x j * Complex.ofReal (Real.exp (-(α i + α j) * t)) :=
            (integral_const_mul _ _).symm
    have key : star x ⬝ᵥ (Matrix.of fun a b : Fin n => ((α a : ℂ) + (α b : ℂ))⁻¹) *ᵥ x
        = Complex.ofReal (∫ t in Ioi (0 : ℝ),
            Complex.normSq (∑ a, x a * Complex.ofReal (Real.exp (-α a * t)))) := by
      calc star x ⬝ᵥ (Matrix.of fun a b : Fin n => ((α a : ℂ) + (α b : ℂ))⁻¹) *ᵥ x
          = ∑ j, ∑ i, (star x) i
              * (Matrix.of fun a b : Fin n => ((α a : ℂ) + (α b : ℂ))⁻¹) i j * x j :=
            Matrix.dot_mulVec_eq_sum_sum _ _ _
        _ = ∑ j, ∑ i, ∫ t in Ioi (0 : ℝ),
              star (x i) * x j * Complex.ofReal (Real.exp (-(α i + α j) * t)) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => step j i
        _ = ∑ j, ∫ t in Ioi (0 : ℝ), ∑ i,
              star (x i) * x j * Complex.ofReal (Real.exp (-(α i + α j) * t)) :=
            Finset.sum_congr rfl fun j _ =>
              (integral_finsetSum _ fun i _ => hInt i j).symm
        _ = ∫ t in Ioi (0 : ℝ), ∑ j, ∑ i,
              star (x i) * x j * Complex.ofReal (Real.exp (-(α i + α j) * t)) :=
            (integral_finsetSum _ fun j _ =>
              integrable_finsetSum _ fun i _ => hInt i j).symm
        _ = ∫ t in Ioi (0 : ℝ), Complex.ofReal
              (Complex.normSq (∑ a, x a * Complex.ofReal (Real.exp (-α a * t)))) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
            rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum,
              Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul, Complex.conj_ofReal, starRingEnd_apply,
              show -(α i + α j) * t = -α i * t + -α j * t by ring, Real.exp_add,
              Complex.ofReal_mul]
            ring
        _ = Complex.ofReal (∫ t in Ioi (0 : ℝ),
              Complex.normSq (∑ a, x a * Complex.ofReal (Real.exp (-α a * t)))) :=
            integral_complex_ofReal
    rw [key]
    exact Complex.zero_le_real.mpr
      (integral_nonneg fun t => Complex.normSq_nonneg _)

/-- T2 (Schur step): entrywise multiplication by `2 (α a + α b)⁻¹` preserves
positive semidefiniteness.  The factor `2 (α a + α b)⁻¹ = (α a / 2 + α b / 2)⁻¹`
is a Cauchy kernel, so this is T1 plus the Schur product theorem. -/
theorem cauchySchur_posSemidef (hα : ∀ a, 0 < α a) {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosSemidef) :
    Matrix.PosSemidef
      (Matrix.of fun a b : Fin n => 2 * ((α a : ℂ) + (α b : ℂ))⁻¹ * P a b) := by
  have hK2 := cauchyKernel_posSemidef (α := fun c => α c / 2) fun c => half_pos (hα c)
  have hfact : (Matrix.of fun a b : Fin n => 2 * ((α a : ℂ) + (α b : ℂ))⁻¹ * P a b)
      = Matrix.hadamard
          (Matrix.of fun a b : Fin n => (((α a / 2 : ℝ) : ℂ) + ((α b / 2 : ℝ) : ℂ))⁻¹)
          P := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.hadamard_apply, Matrix.of_apply]
    have h1 : ((α a / 2 : ℝ) : ℂ) + ((α b / 2 : ℝ) : ℂ)
        = ((α a : ℂ) + (α b : ℂ)) * 2⁻¹ := by
      push_cast
      ring
    rw [h1, mul_inv, inv_inv]
    ring
  rw [hfact]
  exact hK2.hadamard hP

/-- Entrywise identity behind T3: `1 + X` equals the entrywise kernel
`2 (α a + α b)⁻¹` applied to `A + Δ`, where `A = diagonal α`. -/
lemma one_add_lyapunovInv_eq (hα : ∀ a, 0 < α a) (Δ : Matrix (Fin n) (Fin n) ℂ) :
    (1 : Matrix (Fin n) (Fin n) ℂ)
        + (Matrix.of fun a b : Fin n => 2 * ((α a : ℂ) + (α b : ℂ))⁻¹ * Δ a b)
      = Matrix.of fun a b : Fin n => 2 * ((α a : ℂ) + (α b : ℂ))⁻¹
          * ((Matrix.diagonal (fun c => (α c : ℂ)) + Δ) a b) := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.add_apply, Matrix.of_apply]
  rcases eq_or_ne a b with rfl | hab
  · simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
    have h2a : ((α a : ℂ)) + (α a : ℂ) ≠ 0 := by
      exact_mod_cast (add_pos (hα a) (hα a)).ne'
    have hexp : (2 : ℂ) * ((α a : ℂ) + (α a : ℂ))⁻¹ * ((α a : ℂ) + Δ a a)
        = ((α a : ℂ) + (α a : ℂ)) * ((α a : ℂ) + (α a : ℂ))⁻¹
          + 2 * ((α a : ℂ) + (α a : ℂ))⁻¹ * Δ a a := by ring
    rw [hexp, mul_inv_cancel₀ h2a]
  · simp only [Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
    ring

/-- T3, upper half: if `A + Δ ≽ 0` for `A = diagonal α`, then `1 + X ≽ 0` for
`X = L_A⁻¹(Δ)`, the matrix with entries `2 (α a + α b)⁻¹ Δ a b`. -/
theorem one_add_lyapunovInv_posSemidef (hα : ∀ a, 0 < α a)
    {Δ : Matrix (Fin n) (Fin n) ℂ}
    (h : (Matrix.diagonal (fun c => (α c : ℂ)) + Δ).PosSemidef) :
    ((1 : Matrix (Fin n) (Fin n) ℂ)
        + Matrix.of fun a b : Fin n =>
            2 * ((α a : ℂ) + (α b : ℂ))⁻¹ * Δ a b).PosSemidef := by
  rw [one_add_lyapunovInv_eq hα Δ]
  exact cauchySchur_posSemidef hα h

/-- T3, lower half: if `A - Δ ≽ 0` for `A = diagonal α`, then `1 - X ≽ 0`. -/
theorem one_sub_lyapunovInv_posSemidef (hα : ∀ a, 0 < α a)
    {Δ : Matrix (Fin n) (Fin n) ℂ}
    (h : (Matrix.diagonal (fun c => (α c : ℂ)) - Δ).PosSemidef) :
    ((1 : Matrix (Fin n) (Fin n) ℂ)
        - Matrix.of fun a b : Fin n =>
            2 * ((α a : ℂ) + (α b : ℂ))⁻¹ * Δ a b).PosSemidef := by
  have h' : (Matrix.diagonal (fun c => (α c : ℂ)) + -Δ).PosSemidef := by
    rwa [← sub_eq_add_neg]
  have hplus := one_add_lyapunovInv_posSemidef hα h'
  have hneg : (Matrix.of fun a b : Fin n => 2 * ((α a : ℂ) + (α b : ℂ))⁻¹ * (-Δ) a b)
      = -Matrix.of fun a b : Fin n => 2 * ((α a : ℂ) + (α b : ℂ))⁻¹ * Δ a b := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.of_apply, Matrix.neg_apply]
    ring
  rwa [hneg, ← sub_eq_add_neg] at hplus

/-- T3 (key order bound): with `A = diagonal α`, `α > 0` entrywise, the
hypotheses `-A ≼ Δ ≼ A` force `-1 ≼ X ≼ 1` for `X = L_A⁻¹(Δ)` given by
`X a b = 2 (α a + α b)⁻¹ Δ a b`. -/
theorem lyapunovInv_order_bounds (hα : ∀ a, 0 < α a)
    {Δ : Matrix (Fin n) (Fin n) ℂ}
    (h₁ : (Matrix.diagonal (fun c => (α c : ℂ)) - Δ).PosSemidef)
    (h₂ : (Matrix.diagonal (fun c => (α c : ℂ)) + Δ).PosSemidef) :
    ((1 : Matrix (Fin n) (Fin n) ℂ)
        - Matrix.of fun a b : Fin n =>
            2 * ((α a : ℂ) + (α b : ℂ))⁻¹ * Δ a b).PosSemidef
      ∧ ((1 : Matrix (Fin n) (Fin n) ℂ)
        + Matrix.of fun a b : Fin n =>
            2 * ((α a : ℂ) + (α b : ℂ))⁻¹ * Δ a b).PosSemidef :=
  ⟨one_sub_lyapunovInv_posSemidef hα h₁, one_add_lyapunovInv_posSemidef hα h₂⟩

/-- T4 (the map identity): `X = L_A⁻¹(Δ)` indeed solves the Lyapunov equation,
`A * X + X * A = 2 • Δ`, i.e. `(A X + X A) / 2 = Δ`. -/
theorem lyapunov_map_lyapunovInv (hα : ∀ a, 0 < α a)
    (Δ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.diagonal (fun c => (α c : ℂ))
          * (Matrix.of fun a b : Fin n => 2 * ((α a : ℂ) + (α b : ℂ))⁻¹ * Δ a b)
        + (Matrix.of fun a b : Fin n => 2 * ((α a : ℂ) + (α b : ℂ))⁻¹ * Δ a b)
          * Matrix.diagonal (fun c => (α c : ℂ))
      = (2 : ℂ) • Δ := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hs : ((α a : ℂ)) + (α b : ℂ) ≠ 0 := by
    exact_mod_cast (add_pos (hα a) (hα b)).ne'
  calc (α a : ℂ) * (2 * ((α a : ℂ) + (α b : ℂ))⁻¹ * Δ a b)
        + 2 * ((α a : ℂ) + (α b : ℂ))⁻¹ * Δ a b * (α b : ℂ)
      = 2 * Δ a b * (((α a : ℂ) + (α b : ℂ)) * ((α a : ℂ) + (α b : ℂ))⁻¹) := by ring
    _ = 2 * Δ a b := by rw [mul_inv_cancel₀ hs, mul_one]

/-- T5 (hermiticity): `X = L_A⁻¹(Δ)` is Hermitian whenever `Δ` is, since the
kernel `2 (α a + α b)⁻¹` is real and symmetric. -/
theorem lyapunovInv_isHermitian {Δ : Matrix (Fin n) (Fin n) ℂ}
    (hΔ : Δ.IsHermitian) :
    (Matrix.of fun a b : Fin n =>
        2 * ((α a : ℂ) + (α b : ℂ))⁻¹ * Δ a b).IsHermitian := by
  have hco : ∀ u v : Fin n, (2 : ℂ) * ((α u : ℂ) + (α v : ℂ))⁻¹
      = ((2 * (α u + α v)⁻¹ : ℝ) : ℂ) := by
    intro u v
    push_cast
    ring
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [Matrix.of_apply]
  rw [hco j i, hco i j, star_mul', ← starRingEnd_apply, Complex.conj_ofReal,
    hΔ.apply i j, add_comm (α j) (α i)]

end FRouting
