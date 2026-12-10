import FRouting.SourceDomination
import FRouting.CompatibleOutput

/-!
# Matrix source domination and positive-map transport

This file upgrades the coordinate Cauchy--Schwarz estimate in
`SourceDomination` to the matrix Loewner inequality used by the paper, and
records its transport through an arbitrary positivity-preserving linear map.
-/

namespace FRouting

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

/-- Schmidt-form vector on the product basis. -/
noncomputable def schmidtVector {d : ℕ} (lam : Fin d → ℝ) :
    Fin d × Fin d → ℂ :=
  fun p ↦ if p.1 = p.2 then (Real.sqrt (lam p.1) : ℂ) else 0

/-- Rank-one density operator of the Schmidt-form vector. -/
noncomputable def schmidtPureMatrix {d : ℕ} (lam : Fin d → ℝ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.vecMulVec (schmidtVector lam) (star (schmidtVector lam))

/-- The matrix `I_L ⊗ ρ_R` in the Schmidt product basis. -/
noncomputable def schmidtRightReference {d : ℕ} (lam : Fin d → ℝ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.diagonal fun p ↦ (lam p.2 : ℂ)

theorem star_schmidtVector_dotProduct {d : ℕ} (lam : Fin d → ℝ)
    (v : Fin d × Fin d → ℂ) :
    star (schmidtVector lam) ⬝ᵥ v =
      ∑ r : Fin d, (Real.sqrt (lam r) : ℂ) * v (r, r) := by
  classical
  rw [dotProduct, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _hr
  rw [Finset.sum_eq_single r]
  · simp [schmidtVector]
  · intro x _hx hxr
    simp [schmidtVector, Ne.symm hxr]
  · intro hr
    exact (hr (Finset.mem_univ r)).elim

theorem schmidtRightReference_quadratic {d : ℕ} (lam : Fin d → ℝ)
    (v : Fin d × Fin d → ℂ) :
    star v ⬝ᵥ (schmidtRightReference lam *ᵥ v) =
      ∑ p : Fin d × Fin d, (lam p.2 : ℂ) * ‖v p‖ ^ 2 := by
  simp only [schmidtRightReference, dotProduct]
  apply Finset.sum_congr rfl
  intro p _hp
  rw [Matrix.mulVec_diagonal]
  calc
    star (v p) * ((lam p.2 : ℂ) * v p) =
        (lam p.2 : ℂ) * (star (v p) * v p) := by ring
    _ = (lam p.2 : ℂ) * (‖v p‖ ^ 2 : ℂ) := by
      congr 1
      simpa using Complex.conj_mul' (v p)

theorem schmidtPureMatrix_quadratic {d : ℕ} (lam : Fin d → ℝ)
    (v : Fin d × Fin d → ℂ) :
    star v ⬝ᵥ (schmidtPureMatrix lam *ᵥ v) =
      (‖∑ r : Fin d, (Real.sqrt (lam r) : ℂ) * v (r, r)‖ ^ 2 : ℂ) := by
  let ψ := schmidtVector lam
  let z : ℂ := star ψ ⬝ᵥ v
  have hmul : schmidtPureMatrix lam *ᵥ v = z • ψ := by
    funext p
    change (∑ q, ψ p * star (ψ q) * v q) = z * ψ p
    change (∑ q, ψ p * star (ψ q) * v q) =
      (∑ q, star (ψ q) * v q) * ψ p
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _hq
    ring
  rw [hmul, dotProduct_smul]
  have hconj : star v ⬝ᵥ ψ = star z := by
    dsimp only [z]
    rw [star_dotProduct]
  rw [hconj]
  change z * star z = (‖_‖ ^ 2 : ℂ)
  rw [show (∑ r : Fin d, (Real.sqrt (lam r) : ℂ) * v (r, r)) = z by
    simpa only [z, ψ] using (star_schmidtVector_dotProduct lam v).symm]
  simpa using Complex.mul_conj' z

/-- Matrix form of `|ψ⟩⟨ψ| ≼ d(I⊗ρ_R)` on the Schmidt support. -/
theorem source_domination_matrix {d : ℕ} (lam : Fin d → ℝ)
    (hlam : ∀ r, 0 ≤ lam r) :
    (((d : ℝ) : ℂ) • schmidtRightReference lam -
      schmidtPureMatrix lam).PosSemidef := by
  have href : (schmidtRightReference lam).PosSemidef := by
    unfold schmidtRightReference
    rw [posSemidef_diagonal_iff]
    intro p
    exact Complex.zero_le_real.mpr (hlam p.2)
  have hpure : (schmidtPureMatrix lam).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star (schmidtVector lam)
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((href.smul (Nat.cast_nonneg d)).1.sub hpure.1)
  intro v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, schmidtRightReference_quadratic,
    schmidtPureMatrix_quadratic]
  have h := source_domination lam hlam v
  rw [Complex.nonneg_iff]
  constructor
  · norm_cast
    simpa [nsmul_eq_mul] using sub_nonneg.mpr h
  · norm_num [pow_two]

/-- A complex-linear matrix map preserves positive semidefiniteness. -/
def PreservesPosSemidef {N M : Type*}
    (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix M M ℂ) : Prop :=
  ∀ A, A.PosSemidef → (Φ A).PosSemidef

/-- Source domination transported through a positivity-preserving linear
map.  The two displayed equalities are the protocol-specific identification
of the pure output and the product reference output. -/
theorem source_domination_after_positive_map {d m : ℕ} (lam : Fin d → ℝ)
    (hlam : ∀ r, 0 ≤ lam r)
    (Φ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin m) (Fin m) ℂ)
    (hΦ : PreservesPosSemidef Φ)
    (τ Ω : Matrix (Fin m) (Fin m) ℂ)
    (hτ : Φ (schmidtPureMatrix lam) = τ)
    (hΩ : Φ (schmidtRightReference lam) = ((d : ℝ) : ℂ) • Ω) :
    ((((d : ℝ) ^ 2 : ℝ) : ℂ) • Ω - τ).PosSemidef := by
  have hmap := hΦ _ (source_domination_matrix lam hlam)
  rw [map_sub, map_smul, hτ, hΩ] at hmap
  convert hmap using 1
  push_cast
  module

end FRouting
