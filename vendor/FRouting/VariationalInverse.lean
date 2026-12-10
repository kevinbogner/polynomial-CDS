import Mathlib

/-!
# Variational characterization of the inverse quadratic form

Formalizes the display (eq:variational-inverse) of an earlier version of the
manuscript: for a positive definite symmetric linear map `L` on a real inner
product space, `⟪v, L⁻¹ v⟫ = max_X (2 ⟪v, X⟫ - ⟪X, L X⟫)`.

The two statements below give the two halves in inverse-free form, with
`v = L u` (the identity is only ever applied to vectors in the range of the
Lyapunov map, via its Moore-Penrose inverse, so this form is the one
actually used):

* `FRouting.trial_le_quadratic`: every trial value is at most `⟪u, L u⟫`.
* `FRouting.trial_eq_quadratic_at_argmax`: the trial value at `X = u`
  equals `⟪u, L u⟫`, so the maximum is attained.

Only positive semidefiniteness is needed for the bound; invertibility of `L`
on a support enters downstream when choosing `u`.
-/

namespace FRouting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped RealInnerProductSpace

/-- Trial-value bound: for `L` symmetric and positive semidefinite and any
`u X`, the trial value of the paper's variational formula at `X`, evaluated
for the vector `v = L u`, is at most the quadratic form `⟪u, L u⟫`. -/
theorem trial_le_quadratic (L : E →ₗ[ℝ] E)
    (hsymm : ∀ x y : E, ⟪L x, y⟫ = ⟪x, L y⟫)
    (hpos : ∀ x : E, 0 ≤ ⟪x, L x⟫) (u X : E) :
    2 * ⟪L u, X⟫ - ⟪X, L X⟫ ≤ ⟪u, L u⟫ := by
  have h0 : 0 ≤ ⟪u - X, L (u - X)⟫ := hpos _
  have hexp : ⟪u - X, L (u - X)⟫
      = ⟪u, L u⟫ - ⟪u, L X⟫ - ⟪X, L u⟫ + ⟪X, L X⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have h1 : ⟪u, L X⟫ = ⟪L u, X⟫ := (hsymm u X).symm
  have h2 : ⟪X, L u⟫ = ⟪L u, X⟫ := real_inner_comm (L u) X
  rw [hexp, h1, h2] at h0
  linarith

/-- Attainment: the trial value at `X = u` equals the quadratic form, so
together with `trial_le_quadratic` the maximum in the paper's variational
formula equals `⟪u, L u⟫`. -/
theorem trial_eq_quadratic_at_argmax (L : E →ₗ[ℝ] E) (u : E) :
    2 * ⟪L u, u⟫ - ⟪u, L u⟫ = ⟪u, L u⟫ := by
  rw [real_inner_comm u (L u)]
  ring

end FRouting
