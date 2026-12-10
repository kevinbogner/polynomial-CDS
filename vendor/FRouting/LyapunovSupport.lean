import Mathlib
import FRouting.LyapunovTransport

/-!
# Lyapunov solutions on the support of a positive semidefinite matrix

Extends the transported Lyapunov construction from positive definite matrices
to positive semidefinite matrices.  The order hypotheses force the difference
operator to vanish on the zero eigenspace.  Replacing zero eigenvalues by one
therefore gives a positive definite auxiliary diagonal matrix without changing
the resulting Lyapunov equation on the support.
-/

namespace FRouting

open scoped ComplexOrder Matrix

variable {n : ℕ}

/-- If a diagonal entry of the nonnegative reference spectrum vanishes, then
the corresponding column of a Hermitian difference matrix vanishes under the
two order hypotheses. -/
lemma diagonal_delta_col_eq_zero {α : Fin n → ℝ} {Δ : Matrix (Fin n) (Fin n) ℂ}
    (h₁ : (Matrix.diagonal (fun c => (α c : ℂ)) - Δ).PosSemidef)
    (h₂ : (Matrix.diagonal (fun c => (α c : ℂ)) + Δ).PosSemidef)
    {a : Fin n} (ha : α a = 0) (b : Fin n) : Δ b a = 0 := by
  let e : Fin n → ℂ := Pi.single a 1
  have hminus_diag :
      (Matrix.diagonal (fun c => (α c : ℂ)) - Δ) a a = 0 := by
    have hm := h₁.diag_nonneg (i := a)
    have hp := h₂.diag_nonneg (i := a)
    have hΔaa : Δ a a = 0 := by
      apply le_antisymm
      · have : 0 ≤ -Δ a a := by
          simpa [Matrix.sub_apply, Matrix.diagonal_apply, ha] using hm
        exact neg_nonneg.mp this
      · simpa [Matrix.add_apply, Matrix.diagonal_apply, ha] using hp
    simp [Matrix.sub_apply, ha, hΔaa]
  have hquad : star e ⬝ᵥ
      ((Matrix.diagonal (fun c => (α c : ℂ)) - Δ) *ᵥ e) = 0 := by
    simpa [e] using hminus_diag
  have hmul : (Matrix.diagonal (fun c => (α c : ℂ)) - Δ) *ᵥ e = 0 :=
    (h₁.dotProduct_mulVec_zero_iff (x := e)).mp hquad
  have hb := congrFun hmul b
  have hDba : Matrix.diagonal (fun c => (α c : ℂ)) b a = 0 := by
    rcases eq_or_ne b a with rfl | hba
    · simp [ha]
    · simp [hba]
  simp only [e, Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] at hb
  rw [Matrix.sub_apply, hDba, zero_sub] at hb
  exact neg_eq_zero.mp hb

/-- Row version of `diagonal_delta_col_eq_zero`. -/
lemma diagonal_delta_row_eq_zero {α : Fin n → ℝ} {Δ : Matrix (Fin n) (Fin n) ℂ}
    (hΔ : Δ.IsHermitian)
    (h₁ : (Matrix.diagonal (fun c => (α c : ℂ)) - Δ).PosSemidef)
    (h₂ : (Matrix.diagonal (fun c => (α c : ℂ)) + Δ).PosSemidef)
    {a : Fin n} (ha : α a = 0) (b : Fin n) : Δ a b = 0 := by
  calc
    Δ a b = star (Δ b a) := (hΔ.apply a b).symm
    _ = 0 := by simp [diagonal_delta_col_eq_zero h₁ h₂ ha b]

/-- Replace a zero eigenvalue by one while leaving every positive eigenvalue
unchanged. -/
noncomputable def liftZeroEigenvalues (α : Fin n → ℝ) (a : Fin n) : ℝ :=
  if α a = 0 then 1 else α a

lemma liftZeroEigenvalues_pos {α : Fin n → ℝ} (hα : ∀ a, 0 ≤ α a) (a : Fin n) :
    0 < liftZeroEigenvalues α a := by
  rw [liftZeroEigenvalues]
  split_ifs with ha
  · exact zero_lt_one
  · exact lt_of_le_of_ne (hα a) (Ne.symm ha)

lemma diagonal_lift_sub_posSemidef (α : Fin n → ℝ) :
    (Matrix.diagonal (fun c => (liftZeroEigenvalues α c : ℂ)) -
      Matrix.diagonal (fun c => (α c : ℂ))).PosSemidef := by
  rw [Matrix.diagonal_sub (fun c => (liftZeroEigenvalues α c : ℂ))
    (fun c => (α c : ℂ))]
  apply Matrix.PosSemidef.diagonal
  intro a
  have hdiff : 0 ≤ liftZeroEigenvalues α a - α a := by
    by_cases ha : α a = 0
    · simp [liftZeroEigenvalues, ha]
    · simp [liftZeroEigenvalues, ha]
  change (0 : ℂ) ≤ (liftZeroEigenvalues α a : ℂ) - (α a : ℂ)
  exact_mod_cast hdiff

/-- Diagonal support construction.  For a nonnegative diagonal reference
matrix, the two order inequalities force `Δ` to vanish on the zero
eigenspace, so the inverse Lyapunov formula may use lifted zero eigenvalues. -/
theorem exists_lyapunov_solution_of_diagonal_posSemidef {α : Fin n → ℝ}
    {Δ : Matrix (Fin n) (Fin n) ℂ} (hα : ∀ a, 0 ≤ α a)
    (hΔ : Δ.IsHermitian)
    (h₁ : (Matrix.diagonal (fun c => (α c : ℂ)) - Δ).PosSemidef)
    (h₂ : (Matrix.diagonal (fun c => (α c : ℂ)) + Δ).PosSemidef) :
    ∃ X : Matrix (Fin n) (Fin n) ℂ, X.IsHermitian
      ∧ ((1 : Matrix (Fin n) (Fin n) ℂ) - X).PosSemidef
      ∧ ((1 : Matrix (Fin n) (Fin n) ℂ) + X).PosSemidef
      ∧ Matrix.diagonal (fun c => (α c : ℂ)) * X
          + X * Matrix.diagonal (fun c => (α c : ℂ)) = (2 : ℂ) • Δ := by
  let β : Fin n → ℝ := liftZeroEigenvalues α
  have hβ : ∀ a, 0 < β a := liftZeroEigenvalues_pos hα
  have hdiff :
      (Matrix.diagonal (fun c => (β c : ℂ)) -
        Matrix.diagonal (fun c => (α c : ℂ))).PosSemidef :=
    diagonal_lift_sub_posSemidef α
  have hβsub : (Matrix.diagonal (fun c => (β c : ℂ)) - Δ).PosSemidef := by
    have h := hdiff.add h₁
    have heq :
        (Matrix.diagonal (fun c => (β c : ℂ)) -
            Matrix.diagonal (fun c => (α c : ℂ)))
          + (Matrix.diagonal (fun c => (α c : ℂ)) - Δ)
        = Matrix.diagonal (fun c => (β c : ℂ)) - Δ := by
      abel
    rwa [heq] at h
  have hβadd : (Matrix.diagonal (fun c => (β c : ℂ)) + Δ).PosSemidef := by
    have h := hdiff.add h₂
    have heq :
        (Matrix.diagonal (fun c => (β c : ℂ)) -
            Matrix.diagonal (fun c => (α c : ℂ)))
          + (Matrix.diagonal (fun c => (α c : ℂ)) + Δ)
        = Matrix.diagonal (fun c => (β c : ℂ)) + Δ := by
      abel
    rwa [heq] at h
  let X : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b =>
    2 * ((β a : ℂ) + (β b : ℂ))⁻¹ * Δ a b
  have hbounds := lyapunovInv_order_bounds hβ hβsub hβadd
  refine ⟨X, lyapunovInv_isHermitian hΔ, hbounds.1, hbounds.2, ?_⟩
  refine Matrix.ext fun a b => ?_
  simp only [X, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases ha : α a = 0
  · have hz := diagonal_delta_row_eq_zero hΔ h₁ h₂ ha b
    simp [ha, hz]
  by_cases hb : α b = 0
  · have hz := diagonal_delta_col_eq_zero h₁ h₂ hb a
    simp [hb, hz]
  have hapos : 0 < α a := lt_of_le_of_ne (hα a) (Ne.symm ha)
  have hbpos : 0 < α b := lt_of_le_of_ne (hα b) (Ne.symm hb)
  have hs : ((α a : ℂ) + (α b : ℂ)) ≠ 0 := by
    exact_mod_cast (add_pos hapos hbpos).ne'
  simp only [β, liftZeroEigenvalues, if_neg ha, if_neg hb]
  calc
    (α a : ℂ) * (2 * ((α a : ℂ) + (α b : ℂ))⁻¹ * Δ a b)
          + 2 * ((α a : ℂ) + (α b : ℂ))⁻¹ * Δ a b * (α b : ℂ)
        = 2 * Δ a b *
            (((α a : ℂ) + (α b : ℂ)) * ((α a : ℂ) + (α b : ℂ))⁻¹) := by
          ring
    _ = 2 * Δ a b := by rw [mul_inv_cancel₀ hs, mul_one]

/-- Transport the support construction from a nonnegative diagonal matrix
through a unitary diagonalization. -/
theorem exists_lyapunov_solution_of_unitary_posSemidef
    {τ Δ U : Matrix (Fin n) (Fin n) ℂ} {α : Fin n → ℝ}
    (hα : ∀ a, 0 ≤ α a)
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
  have hDsub :
      (Matrix.diagonal (fun c => (α c : ℂ)) - star U * Δ * U).PosSemidef := by
    have h := star_mul_mul_posSemidef U h₁
    have heq : star U * (τ - Δ) * U
        = Matrix.diagonal (fun c => (α c : ℂ)) - star U * Δ * U := by
      rw [mul_sub, sub_mul, hτconj]
    rwa [heq] at h
  have hDadd :
      (Matrix.diagonal (fun c => (α c : ℂ)) + star U * Δ * U).PosSemidef := by
    have h := star_mul_mul_posSemidef U h₂
    have heq : star U * (τ + Δ) * U
        = Matrix.diagonal (fun c => (α c : ℂ)) + star U * Δ * U := by
      rw [mul_add, add_mul, hτconj]
    rwa [heq] at h
  obtain ⟨Y, hY, hYsub, hYadd, hYeq⟩ :=
    exists_lyapunov_solution_of_diagonal_posSemidef hα hΔ'h hDsub hDadd
  exact ⟨U * Y * star U, mul_mul_star_isHermitian U hY,
    one_sub_conj_posSemidef hU2 hYsub,
    one_add_conj_posSemidef hU2 hYadd,
    lyapunov_eq_conj hU1 hspec hback hYeq⟩

/-- Singular-support extension of the lower-bound Lyapunov step: for every
positive semidefinite `τ`, the order interval `-τ ≤ Δ ≤ τ` has a Hermitian
Lyapunov preimage in the operator interval `-1 ≤ X ≤ 1`. -/
theorem exists_lyapunov_solution_of_posSemidef
    {τ Δ : Matrix (Fin n) (Fin n) ℂ} (hτ : τ.PosSemidef)
    (hΔ : Δ.IsHermitian)
    (h₁ : (τ - Δ).PosSemidef) (h₂ : (τ + Δ).PosSemidef) :
    ∃ X : Matrix (Fin n) (Fin n) ℂ, X.IsHermitian
      ∧ ((1 : Matrix (Fin n) (Fin n) ℂ) - X).PosSemidef
      ∧ ((1 : Matrix (Fin n) (Fin n) ℂ) + X).PosSemidef
      ∧ τ * X + X * τ = (2 : ℂ) • Δ := by
  have hH : τ.IsHermitian := hτ.isHermitian
  refine exists_lyapunov_solution_of_unitary_posSemidef
    (α := hH.eigenvalues)
    (U := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ))
    (fun a => hτ.eigenvalues_nonneg a) ?_ ?_ ?_ hΔ h₁ h₂
  · exact Unitary.coe_star_mul_self _
  · exact Unitary.coe_mul_star_self _
  · have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h

end FRouting
