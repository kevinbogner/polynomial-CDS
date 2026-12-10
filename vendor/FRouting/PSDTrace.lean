import Mathlib

/-!
# Trace estimates for positive semidefinite matrices

Formalizes the trial-value estimate `Tr(Ω X²) ≤ Tr Ω` used inside the
product smoothing lemma (`lem:smoothing`) of an earlier version of the
manuscript: there, `-I ⪯ X ⪯ I` on the support of `Ω` gives
`⟨X, L_Ω(X)⟩ = Tr(Ω X²) ≤ 1` since `Tr Ω = 1`. Everything is stated
for `n × n` complex matrices with the Loewner order hypotheses spelled out
as explicit `PosSemidef` assumptions.

* `trace_mul_posSemidef`: the trace of a product of two positive
  semidefinite matrices is real and nonnegative.
* `posSemidef_one_sub_sq`: if `1 - X` and `1 + X` are positive
  semidefinite (with `X` Hermitian), then so is `1 - X * X`.
* `trace_mul_sq_le_trace`: the trial-value estimate
  `re Tr(Ω (X * X)) ≤ re Tr Ω`.
* `trace_mul_le_trace_mul`: sandwich monotonicity, `re Tr(Ω P) ≤ re Tr(Ω Q)`
  whenever `Q - P` is positive semidefinite.
-/

namespace FRouting

open Matrix
open scoped ComplexOrder MatrixOrder

/-- The trace of a product of two positive semidefinite complex matrices is
real and nonnegative: writing `P = Bᴴ B`, cyclicity of the trace turns
`Tr (P Q)` into the trace of the positive semidefinite matrix `B Q Bᴴ`. -/
theorem trace_mul_posSemidef {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ ((P * Q).trace).re ∧ ((P * Q).trace).im = 0 := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have hkey : (P * Q).trace = (B * Q * Bᴴ).trace := by
    rw [hB, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hpsd : (B * Q * Bᴴ).PosSemidef := hQ.mul_mul_conjTranspose_same B
  have h : (0 : ℂ) ≤ (P * Q).trace := hkey ▸ hpsd.trace_nonneg
  obtain ⟨h₁, h₂⟩ := Complex.nonneg_iff.mp h
  exact ⟨h₁, h₂.symm⟩

/-- If `1 - X` and `1 + X` are positive semidefinite, then so is `1 - X * X`:
the two factors commute, so their product `(1 - X)(1 + X) = 1 - X * X` is
positive semidefinite. -/
theorem posSemidef_one_sub_sq {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (_hX : X.IsHermitian)
    (h₁ : ((1 : Matrix (Fin n) (Fin n) ℂ) - X).PosSemidef)
    (h₂ : ((1 : Matrix (Fin n) (Fin n) ℂ) + X).PosSemidef) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) - X * X).PosSemidef := by
  have hcomm : Commute ((1 : Matrix (Fin n) (Fin n) ℂ) - X)
      ((1 : Matrix (Fin n) (Fin n) ℂ) + X) := by
    show ((1 : Matrix (Fin n) (Fin n) ℂ) - X) * (1 + X)
        = (1 + X) * (1 - X)
    noncomm_ring
  have h : (0 : Matrix (Fin n) (Fin n) ℂ)
      ≤ ((1 : Matrix (Fin n) (Fin n) ℂ) - X) * (1 + X) :=
    hcomm.mul_nonneg h₁.nonneg h₂.nonneg
  have heq : ((1 : Matrix (Fin n) (Fin n) ℂ) - X) * (1 + X) = 1 - X * X := by
    noncomm_ring
  rw [heq] at h
  exact Matrix.nonneg_iff_posSemidef.mp h

/-- The trial-value estimate from the paper's smoothing lemma: if `Ω` is
positive semidefinite and `-1 ⪯ X ⪯ 1` in the Loewner order, then
`re Tr(Ω X²) ≤ re Tr Ω`. -/
theorem trace_mul_sq_le_trace {n : ℕ} {Ω X : Matrix (Fin n) (Fin n) ℂ}
    (hΩ : Ω.PosSemidef) (hX : X.IsHermitian)
    (h₁ : ((1 : Matrix (Fin n) (Fin n) ℂ) - X).PosSemidef)
    (h₂ : ((1 : Matrix (Fin n) (Fin n) ℂ) + X).PosSemidef) :
    ((Ω * (X * X)).trace).re ≤ (Ω.trace).re := by
  have hpsd : ((1 : Matrix (Fin n) (Fin n) ℂ) - X * X).PosSemidef :=
    posSemidef_one_sub_sq hX h₁ h₂
  have h := (trace_mul_posSemidef hΩ hpsd).1
  have hexp : (Ω * ((1 : Matrix (Fin n) (Fin n) ℂ) - X * X)).trace
      = Ω.trace - (Ω * (X * X)).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
  rw [hexp, Complex.sub_re, sub_nonneg] at h
  exact h

/-- Sandwich monotonicity of the trace against a positive semidefinite
matrix: if `Q - P` is positive semidefinite, then `re Tr(Ω P) ≤ re Tr(Ω Q)`. -/
theorem trace_mul_le_trace_mul {n : ℕ} {Ω P Q : Matrix (Fin n) (Fin n) ℂ}
    (hΩ : Ω.PosSemidef) (h : (Q - P).PosSemidef) (_hP : P.PosSemidef) :
    ((Ω * P).trace).re ≤ ((Ω * Q).trace).re := by
  have h₀ := (trace_mul_posSemidef hΩ h).1
  have hexp : (Ω * (Q - P)).trace = (Ω * Q).trace - (Ω * P).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub]
  rw [hexp, Complex.sub_re, sub_nonneg] at h₀
  exact h₀

end FRouting
