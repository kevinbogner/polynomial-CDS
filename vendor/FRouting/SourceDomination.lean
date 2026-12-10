import Mathlib

/-!
# Source domination

Formalizes the first inequality of the source-domination lemma
(lem:source-domination) of the paper: for the Schmidt-form state
`|ψ⟩ = ∑_r √λ_r |r⟩|r⟩` with weights `λ_r ≥ 0`, the operator inequality
`|ψ⟩⟨ψ| ≼ d · I ⊗ ρ_R` holds on the Schmidt support, where
`ρ_R = ∑_r λ_r |r⟩⟨r|`.

The statement below is the defining quadratic-form instance of that operator
inequality: for every vector `v` on the product index set,
`|⟨ψ|v⟩|² ≤ d · ⟨v| I ⊗ ρ_R |v⟩`. In coordinates, `⟨ψ|v⟩ = ∑_r √λ_r v_{r,r}`
and `⟨v| I ⊗ ρ_R |v⟩ = ∑_{r,s} λ_s |v_{r,s}|²`. The matrix form used by the
preconditioning layer will be derived from this instance when that layer is
formalized.

The proof is the paper's: Cauchy-Schwarz on the diagonal, then domination of
the diagonal sum by the full sum.
-/

namespace FRouting

open Finset

/-- Quadratic-form instance of `|ψ⟩⟨ψ| ≼ d · I ⊗ ρ_R` for the Schmidt-form
state with weights `lam`. -/
theorem source_domination {d : ℕ} (lam : Fin d → ℝ) (hlam : ∀ r, 0 ≤ lam r)
    (v : Fin d × Fin d → ℂ) :
    ‖∑ r, (Real.sqrt (lam r) : ℂ) * v (r, r)‖ ^ 2
      ≤ d * ∑ p : Fin d × Fin d, lam p.2 * ‖v p‖ ^ 2 := by
  -- Triangle inequality entrywise: `‖∑_r √λ_r v_{r,r}‖ ≤ ∑_r √λ_r ‖v_{r,r}‖`.
  have htri : ‖∑ r, (Real.sqrt (lam r) : ℂ) * v (r, r)‖
      ≤ ∑ r, Real.sqrt (lam r) * ‖v (r, r)‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun r _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  -- Cauchy-Schwarz with the all-ones vector:
  -- `(∑_r √λ_r ‖v_{r,r}‖)² ≤ d · ∑_r λ_r ‖v_{r,r}‖²`.
  have hcs : (∑ r, Real.sqrt (lam r) * ‖v (r, r)‖) ^ 2
      ≤ d * ∑ r, lam r * ‖v (r, r)‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d)))
      (f := fun r => Real.sqrt (lam r) * ‖v (r, r)‖)
    simpa [mul_pow, Real.sq_sqrt (hlam _), card_univ] using h
  -- The diagonal sum is dominated by the full sum.
  have hdiag : ∑ r, lam r * ‖v (r, r)‖ ^ 2
      ≤ ∑ p : Fin d × Fin d, lam p.2 * ‖v p‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun r _ => ?_
    exact Finset.single_le_sum
      (f := fun s => lam s * ‖v (r, s)‖ ^ 2)
      (fun s _ => mul_nonneg (hlam s) (sq_nonneg _)) (mem_univ r)
  calc ‖∑ r, (Real.sqrt (lam r) : ℂ) * v (r, r)‖ ^ 2
      ≤ (∑ r, Real.sqrt (lam r) * ‖v (r, r)‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ d * ∑ r, lam r * ‖v (r, r)‖ ^ 2 := hcs
    _ ≤ d * ∑ p : Fin d × Fin d, lam p.2 * ‖v p‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg d)

end FRouting
