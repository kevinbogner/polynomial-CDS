import Mathlib
import FRouting.LyapunovKernel

/-!
# Unitary transport of the Lyapunov solution, positive definite case

Formalizes the operator-order step in the lower-bound half of Lemma
`lem:smoothing` ("Smoothing bounds") of an earlier version of the
manuscript: for a positive definite `τ` and a Hermitian `Δ` with
`-τ ≼ Δ ≼ τ`, the Lyapunov equation `τ X + X τ = 2 Δ` has a Hermitian
solution `X = L_τ⁻¹(Δ)` with `-1 ≼ X ≼ 1`.  The diagonal case is proved in
`FRouting.LyapunovKernel`; this file transports it to a general positive
definite `τ` by conjugation with the eigenvector unitary provided by the
spectral theorem.

Contents:

* `FRouting.mul_mul_star_isHermitian`, `FRouting.star_mul_mul_posSemidef`,
  `FRouting.one_sub_conj_posSemidef`, `FRouting.one_add_conj_posSemidef`:
  conjugation preserves hermiticity, positive semidefiniteness, and the unit
  order bounds.
* `FRouting.lyapunov_eq_conj`: conjugation transports the diagonal Lyapunov
  identity back to `τ`.
* `FRouting.exists_lyapunov_solution_of_unitary`: the transport step, stated
  for any unitary `U` with `τ = U * D * star U`, `D` the diagonal of a
  positive vector.
* `FRouting.exists_lyapunov_solution_of_posDef`: the main statement for
  positive definite `τ`, obtained via the spectral theorem.
-/

namespace FRouting

open scoped ComplexOrder Matrix

/-- Conjugation `Y ↦ U * Y * star U` preserves hermiticity. -/
lemma mul_mul_star_isHermitian {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y.IsHermitian) :
    (U * Y * star U).IsHermitian := by
  rw [Matrix.star_eq_conjTranspose]
  exact Matrix.isHermitian_mul_mul_conjTranspose U hY

/-- Conjugation `M ↦ star U * M * U` preserves positive semidefiniteness. -/
lemma star_mul_mul_posSemidef {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) :
    (star U * M * U).PosSemidef := by
  have h := hM.conjTranspose_mul_mul_same U
  rwa [← Matrix.star_eq_conjTranspose] at h

/-- If `1 - Y ≽ 0` and `U * star U = 1`, then `1 - U * Y * star U ≽ 0`. -/
lemma one_sub_conj_posSemidef {n : ℕ} {U Y : Matrix (Fin n) (Fin n) ℂ}
    (hU2 : U * star U = 1)
    (hY : ((1 : Matrix (Fin n) (Fin n) ℂ) - Y).PosSemidef) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) - U * Y * star U).PosSemidef := by
  have h := hY.mul_mul_conjTranspose_same U
  have heq : U * ((1 : Matrix (Fin n) (Fin n) ℂ) - Y) * Uᴴ
      = 1 - U * Y * star U := by
    rw [mul_sub, sub_mul, mul_one, ← Matrix.star_eq_conjTranspose, hU2]
  rwa [heq] at h

/-- If `1 + Y ≽ 0` and `U * star U = 1`, then `1 + U * Y * star U ≽ 0`. -/
lemma one_add_conj_posSemidef {n : ℕ} {U Y : Matrix (Fin n) (Fin n) ℂ}
    (hU2 : U * star U = 1)
    (hY : ((1 : Matrix (Fin n) (Fin n) ℂ) + Y).PosSemidef) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) + U * Y * star U).PosSemidef := by
  have h := hY.mul_mul_conjTranspose_same U
  have heq : U * ((1 : Matrix (Fin n) (Fin n) ℂ) + Y) * Uᴴ
      = 1 + U * Y * star U := by
    rw [mul_add, add_mul, mul_one, ← Matrix.star_eq_conjTranspose, hU2]
  rwa [heq] at h

/-- Conjugation transports the Lyapunov identity for `D` to one for
`τ = U * D * star U`. -/
lemma lyapunov_eq_conj {n : ℕ} {τ Δ U D Y : Matrix (Fin n) (Fin n) ℂ}
    (hU1 : star U * U = 1) (hspec : τ = U * D * star U)
    (hback : U * (star U * Δ * U) * star U = Δ)
    (hmap : D * Y + Y * D = (2 : ℂ) • (star U * Δ * U)) :
    τ * (U * Y * star U) + (U * Y * star U) * τ = (2 : ℂ) • Δ := by
  have hc₁ : ∀ M : Matrix (Fin n) (Fin n) ℂ, star U * (U * M) = M := fun M => by
    rw [← mul_assoc, hU1, one_mul]
  have h1 : τ * (U * Y * star U) = U * (D * Y) * star U := by
    rw [hspec]
    simp only [mul_assoc, hc₁]
  have h2 : (U * Y * star U) * τ = U * (Y * D) * star U := by
    rw [hspec]
    simp only [mul_assoc, hc₁]
  rw [h1, h2, ← add_mul, ← mul_add, hmap, Matrix.mul_smul, Matrix.smul_mul, hback]

/-- Transport step: if `τ = U * D * star U` with `U` unitary and
`D = diagonal α`, `α > 0` entrywise, then the hypotheses `-τ ≼ Δ ≼ τ` produce
a Hermitian `X` solving `τ X + X τ = 2 Δ` with `-1 ≼ X ≼ 1`.  The witness is
the conjugated diagonal-case solution `U * L_D⁻¹(star U * Δ * U) * star U`. -/
theorem exists_lyapunov_solution_of_unitary {n : ℕ} {τ Δ U : Matrix (Fin n) (Fin n) ℂ}
    {α : Fin n → ℝ} (hα : ∀ a, 0 < α a)
    (hU1 : star U * U = 1) (hU2 : U * star U = 1)
    (hspec : τ = U * Matrix.diagonal (fun c => (α c : ℂ)) * star U)
    (hΔ : Δ.IsHermitian)
    (h₁ : (τ - Δ).PosSemidef) (h₂ : (τ + Δ).PosSemidef) :
    ∃ X : Matrix (Fin n) (Fin n) ℂ, X.IsHermitian
      ∧ ((1 : Matrix (Fin n) (Fin n) ℂ) - X).PosSemidef
      ∧ ((1 : Matrix (Fin n) (Fin n) ℂ) + X).PosSemidef
      ∧ τ * X + X * τ = (2 : ℂ) • Δ := by
  have hc₁ : ∀ M : Matrix (Fin n) (Fin n) ℂ, star U * (U * M) = M := fun M => by
    rw [← mul_assoc, hU1, one_mul]
  have hc₂ : ∀ M : Matrix (Fin n) (Fin n) ℂ, U * (star U * M) = M := fun M => by
    rw [← mul_assoc, hU2, one_mul]
  have hτconj : star U * τ * U = Matrix.diagonal (fun c => (α c : ℂ)) := by
    rw [hspec]
    simp only [mul_assoc, hc₁, hU1, mul_one]
  have hback : U * (star U * Δ * U) * star U = Δ := by
    simp only [mul_assoc, hc₂, hU2, mul_one]
  have hΔ'h : (star U * Δ * U).IsHermitian := by
    rw [Matrix.star_eq_conjTranspose]
    exact Matrix.isHermitian_conjTranspose_mul_mul U hΔ
  have hDsub : (Matrix.diagonal (fun c => (α c : ℂ)) - star U * Δ * U).PosSemidef := by
    have h := star_mul_mul_posSemidef U h₁
    have heq : star U * (τ - Δ) * U
        = Matrix.diagonal (fun c => (α c : ℂ)) - star U * Δ * U := by
      rw [mul_sub, sub_mul, hτconj]
    rwa [heq] at h
  have hDadd : (Matrix.diagonal (fun c => (α c : ℂ)) + star U * Δ * U).PosSemidef := by
    have h := star_mul_mul_posSemidef U h₂
    have heq : star U * (τ + Δ) * U
        = Matrix.diagonal (fun c => (α c : ℂ)) + star U * Δ * U := by
      rw [mul_add, add_mul, hτconj]
    rwa [heq] at h
  have hb := lyapunovInv_order_bounds hα hDsub hDadd
  exact ⟨U * (Matrix.of fun a b : Fin n =>
      2 * ((α a : ℂ) + (α b : ℂ))⁻¹ * (star U * Δ * U) a b) * star U,
    mul_mul_star_isHermitian U (lyapunovInv_isHermitian hΔ'h),
    one_sub_conj_posSemidef hU2 hb.1,
    one_add_conj_posSemidef hU2 hb.2,
    lyapunov_eq_conj hU1 hspec hback (lyapunov_map_lyapunovInv hα _)⟩

/-- Main statement (Lemma `lem:smoothing` of the earlier manuscript,
lower-bound half, positive definite case): for positive definite `τ` and
Hermitian `Δ` with `-τ ≼ Δ ≼ τ`, there is a Hermitian `X` with
`-1 ≼ X ≼ 1` and `τ X + X τ = 2 Δ`. -/
theorem exists_lyapunov_solution_of_posDef {n : ℕ} {τ Δ : Matrix (Fin n) (Fin n) ℂ}
    (hτ : τ.PosDef) (hΔ : Δ.IsHermitian)
    (h₁ : (τ - Δ).PosSemidef) (h₂ : (τ + Δ).PosSemidef) :
    ∃ X : Matrix (Fin n) (Fin n) ℂ, X.IsHermitian
      ∧ ((1 : Matrix (Fin n) (Fin n) ℂ) - X).PosSemidef
      ∧ ((1 : Matrix (Fin n) (Fin n) ℂ) + X).PosSemidef
      ∧ τ * X + X * τ = (2 : ℂ) • Δ := by
  have hH : τ.IsHermitian := hτ.isHermitian
  refine exists_lyapunov_solution_of_unitary (α := hH.eigenvalues)
    (U := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ))
    (fun a => hτ.eigenvalues_pos a) ?_ ?_ ?_ hΔ h₁ h₂
  · exact Unitary.coe_star_mul_self _
  · exact Unitary.coe_mul_star_self _
  · have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h

end FRouting
