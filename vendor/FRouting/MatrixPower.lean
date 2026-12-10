import Mathlib

/-!
# Complex powers of a positive semidefinite matrix on its support

Formalization of the complex powers `Ω ^ (h + i t)` of the product state that
enter the cyclic trace features of the paper (display `eq:cyclic-feature`,
"Each point ζ in that sample space gives a cyclic trace feature
`F_ζ(x,y) = Tr[Ω^{h₀+it₀} O₀ ⋯ Ω^{h_{j+1}+it_{j+1}} O_{j+1}]`").  The paper
uses the support convention: a complex power of `Ω` acts as `λ ↦ λ^z` on the
nonzero eigenvalues and as `0` on the kernel, so that a purely imaginary power
is the unitary power on the support.

Given `hΩ : Ω.PosSemidef` for `Ω : Matrix (Fin n) (Fin n) ℂ`, write
`U := hΩ.1.eigenvectorUnitary` and `α := hΩ.1.eigenvalues` for the spectral
data of `Ω` (`Matrix.IsHermitian.spectral_theorem`).

Main results:
* `mpow` (T1): `mpow hΩ z = U * diagonal (α a ↦ if α a = 0 then 0 else (α a)^z) * star U`,
  together with the support projection `suppProj hΩ`.
* `mpow_mul_mpow`, `mpow_one`, `mpow_zero`, `mpow_mul_suppProj`,
  `suppProj_mul_mpow` (T2): the semigroup law `Ω^z Ω^w = Ω^{z+w}`, the
  normalizations `Ω^1 = Ω` and `Ω^0 = suppProj`, and absorption of the
  support projection.
* `mpow_posSemidef`, `mpow_isHermitian` (T3): real powers `Ω^{h}` are
  positive semidefinite (hence Hermitian).
* `star_mpow_mul_mpow` (T4): imaginary powers are partial isometries,
  `(Ω^{it})^* Ω^{it} = suppProj`, the algebraic form of "a purely imaginary
  power is the unitary power on the support".
* `trace_mpow` (T5): `Tr Ω^{h} = ∑ a, (if α a = 0 then 0 else (α a)^h)` for
  real `h`, the quantity behind `Tr Ω = 1` in the noncommutative Hölder step.
-/

namespace FRouting

open Matrix Complex ComplexOrder

variable {n : ℕ} {Ω : Matrix (Fin n) (Fin n) ℂ}

/-- T1: complex power of a positive semidefinite matrix via its spectral
decomposition, with the support convention `0^z = 0` on the kernel. -/
noncomputable def mpow (hΩ : Ω.PosSemidef) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (hΩ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
    Matrix.diagonal (fun a =>
      if hΩ.1.eigenvalues a = 0 then 0 else (hΩ.1.eigenvalues a : ℂ) ^ z) *
    star (hΩ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)

/-- T1: the orthogonal projection onto the support of `Ω`, i.e. the spectral
projection of the nonzero eigenvalues. -/
noncomputable def suppProj (hΩ : Ω.PosSemidef) : Matrix (Fin n) (Fin n) ℂ :=
  (hΩ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
    Matrix.diagonal (fun a => if hΩ.1.eigenvalues a = 0 then (0 : ℂ) else 1) *
    star (hΩ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)

section DiagonalConjugation

/-- Conjugations of diagonal matrices by a fixed unitary multiply by
multiplying the diagonals entrywise. -/
private lemma unitary_conj_mul (U : Matrix.unitaryGroup (Fin n) ℂ) (d e : Fin n → ℂ) :
    ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
        star (U : Matrix (Fin n) (Fin n) ℂ)) *
      ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal e *
        star (U : Matrix (Fin n) (Fin n) ℂ)) =
      (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun a => d a * e a) *
        star (U : Matrix (Fin n) (Fin n) ℂ) := by
  have h : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem U.property
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star (U : Matrix (Fin n) (Fin n) ℂ))
      (U : Matrix (Fin n) (Fin n) ℂ), h, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal d) (Matrix.diagonal e),
    Matrix.diagonal_mul_diagonal]

/-- The star of a diagonal conjugation is the conjugation of the entrywise
starred diagonal. -/
private lemma star_unitary_conj (U : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) :
    star ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
        star (U : Matrix (Fin n) (Fin n) ℂ)) =
      (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun a => star (d a)) *
        star (U : Matrix (Fin n) (Fin n) ℂ) := by
  rw [star_mul, star_mul, star_star, Matrix.star_eq_conjTranspose (Matrix.diagonal d),
    Matrix.diagonal_conjTranspose, Pi.star_def, Matrix.mul_assoc]

/-- Congruence for diagonal conjugations. -/
private lemma unitary_conj_congr (V : Matrix (Fin n) (Fin n) ℂ) {d e : Fin n → ℂ}
    (h : ∀ a, d a = e a) :
    V * Matrix.diagonal d * star V = V * Matrix.diagonal e * star V := by
  rw [funext h]

/-- The trace of a diagonal conjugation is the sum of the diagonal. -/
private lemma trace_unitary_conj (U : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) :
    ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
        star (U : Matrix (Fin n) (Fin n) ℂ)).trace = ∑ a, d a := by
  have h : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem U.property
  rw [Matrix.trace_mul_cycle, h, Matrix.one_mul, Matrix.trace_diagonal]

end DiagonalConjugation

/-- T2: the semigroup law `Ω^z * Ω^w = Ω^(z+w)` for arbitrary complex
exponents, under the support convention. -/
theorem mpow_mul_mpow (hΩ : Ω.PosSemidef) (z w : ℂ) :
    mpow hΩ z * mpow hΩ w = mpow hΩ (z + w) := by
  unfold mpow
  rw [unitary_conj_mul]
  refine unitary_conj_congr _ fun a => ?_
  by_cases h : hΩ.1.eigenvalues a = 0
  · simp [h]
  · simp only [if_neg h]
    exact (Complex.cpow_add z w (Complex.ofReal_ne_zero.mpr h)).symm

/-- Spectral decomposition of `Ω` in the exact shape used by `mpow`. -/
theorem posSemidef_eq_conj_diagonal (hΩ : Ω.PosSemidef) :
    Ω = (hΩ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun a => (hΩ.1.eigenvalues a : ℂ)) *
      star (hΩ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
  conv_lhs => rw [hΩ.1.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

set_option maxRecDepth 1024 in
/-- T2: the first power is `Ω` itself. -/
theorem mpow_one (hΩ : Ω.PosSemidef) : mpow hΩ 1 = Ω := by
  have h1 : mpow hΩ 1 = (hΩ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun a => (hΩ.1.eigenvalues a : ℂ)) *
      star (hΩ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
    unfold mpow
    refine unitary_conj_congr _ fun a => ?_
    by_cases h : hΩ.1.eigenvalues a = 0
    · simp [h]
    · simp [if_neg h, Complex.cpow_one]
  rw [h1, ← posSemidef_eq_conj_diagonal hΩ]

/-- T2: the zeroth power is the support projection. -/
theorem mpow_zero (hΩ : Ω.PosSemidef) : mpow hΩ 0 = suppProj hΩ := by
  unfold mpow suppProj
  refine unitary_conj_congr _ fun a => ?_
  by_cases h : hΩ.1.eigenvalues a = 0 <;> simp [h, Complex.cpow_zero]

/-- T2: the support projection absorbs on the right. -/
theorem mpow_mul_suppProj (hΩ : Ω.PosSemidef) (z : ℂ) :
    mpow hΩ z * suppProj hΩ = mpow hΩ z := by
  unfold mpow suppProj
  rw [unitary_conj_mul]
  refine unitary_conj_congr _ fun a => ?_
  by_cases h : hΩ.1.eigenvalues a = 0 <;> simp [h]

/-- T2: the support projection absorbs on the left. -/
theorem suppProj_mul_mpow (hΩ : Ω.PosSemidef) (z : ℂ) :
    suppProj hΩ * mpow hΩ z = mpow hΩ z := by
  unfold mpow suppProj
  rw [unitary_conj_mul]
  refine unitary_conj_congr _ fun a => ?_
  by_cases h : hΩ.1.eigenvalues a = 0 <;> simp [h]

/-- The diagonal of a real power of `Ω` is the coercion of the real diagonal
`a ↦ if α a = 0 then 0 else (α a) ^ h` (real `rpow`). -/
private lemma mpow_real_diag (hΩ : Ω.PosSemidef) (h : ℝ) (a : Fin n) :
    (if hΩ.1.eigenvalues a = 0 then (0 : ℂ) else (hΩ.1.eigenvalues a : ℂ) ^ (h : ℂ)) =
      ((if hΩ.1.eigenvalues a = 0 then (0 : ℝ) else hΩ.1.eigenvalues a ^ h : ℝ) : ℂ) := by
  by_cases hz : hΩ.1.eigenvalues a = 0
  · simp [hz]
  · simp only [if_neg hz]
    exact (Complex.ofReal_cpow (hΩ.eigenvalues_nonneg a) h).symm

set_option maxRecDepth 1024 in
/-- T3: real powers of a positive semidefinite matrix are positive
semidefinite. -/
theorem mpow_posSemidef (hΩ : Ω.PosSemidef) (h : ℝ) : (mpow hΩ (h : ℂ)).PosSemidef := by
  have hd : (Matrix.diagonal (fun a =>
      ((if hΩ.1.eigenvalues a = 0 then (0 : ℝ) else hΩ.1.eigenvalues a ^ h : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro a
    rw [Complex.zero_le_real]
    by_cases hz : hΩ.1.eigenvalues a = 0
    · simp [hz]
    · simp only [if_neg hz]
      exact Real.rpow_nonneg (hΩ.eigenvalues_nonneg a) h
  have hmain := hd.mul_mul_conjTranspose_same
    (hΩ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have heq : mpow hΩ (h : ℂ) =
      (hΩ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun a =>
          ((if hΩ.1.eigenvalues a = 0 then (0 : ℝ) else hΩ.1.eigenvalues a ^ h : ℝ) : ℂ)) *
        (hΩ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    unfold mpow
    exact unitary_conj_congr _ (mpow_real_diag hΩ h)
  rw [heq]
  exact hmain

/-- T3: real powers of a positive semidefinite matrix are Hermitian. -/
theorem mpow_isHermitian (hΩ : Ω.PosSemidef) (h : ℝ) : (mpow hΩ (h : ℂ)).IsHermitian :=
  (mpow_posSemidef hΩ h).1

/-- T4: imaginary powers are partial isometries with initial projection the
support projection: `(Ω^{it})^* Ω^{it} = suppProj`. -/
theorem star_mpow_mul_mpow (hΩ : Ω.PosSemidef) (t : ℝ) :
    star (mpow hΩ ((t : ℂ) * Complex.I)) * mpow hΩ ((t : ℂ) * Complex.I) = suppProj hΩ := by
  unfold mpow suppProj
  rw [star_unitary_conj, unitary_conj_mul]
  refine unitary_conj_congr _ fun a => ?_
  by_cases hz : hΩ.1.eigenvalues a = 0
  · simp [hz]
  · simp only [if_neg hz]
    have hx0 : (hΩ.1.eigenvalues a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    have harg : (hΩ.1.eigenvalues a : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg (hΩ.eigenvalues_nonneg a)]
      exact Ne.symm Real.pi_ne_zero
    have hneg : (starRingEnd ℂ) ((t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    have hc := Complex.conj_cpow (hΩ.1.eigenvalues a : ℂ)
      ((starRingEnd ℂ) ((t : ℂ) * Complex.I)) harg
    rw [Complex.conj_ofReal, starRingEnd_self_apply, hneg] at hc
    rw [starRingEnd_apply] at hc
    rw [← hc, ← Complex.cpow_add _ _ hx0, neg_add_cancel, Complex.cpow_zero]

/-- T5: the trace of a real power of `Ω` is the sum of the powered nonzero
eigenvalues (real `rpow`, coerced). -/
theorem trace_mpow (hΩ : Ω.PosSemidef) (h : ℝ) :
    (mpow hΩ (h : ℂ)).trace =
      ∑ a, ((if hΩ.1.eigenvalues a = 0 then (0 : ℝ) else hΩ.1.eigenvalues a ^ h : ℝ) : ℂ) := by
  unfold mpow
  rw [trace_unitary_conj]
  exact Finset.sum_congr rfl fun a _ => mpow_real_diag hΩ h a

end FRouting
