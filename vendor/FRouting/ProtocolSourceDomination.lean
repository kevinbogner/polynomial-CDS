import FRouting.FiniteKrausTensor
import FRouting.SourceDominationMatrix

/-!
# Source domination through local routing channels

This file instantiates the matrix source-domination inequality with a pair
of finite Kraus channels.  It identifies the transported reference as the
paper's product state and obtains the exact `d²` constant.
-/

namespace FRouting

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

namespace FiniteKrausChannel

universe uK uL

variable {K : Type uK} [Fintype K]
variable {L : Type uL} [Fintype L]

/-- Right Schmidt marginal in its Schmidt basis. -/
noncomputable def schmidtMarginal {d : ℕ} (lam : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun r ↦ (lam r : ℂ)

theorem schmidtMarginal_posSemidef {d : ℕ} (lam : Fin d → ℝ)
    (hlam : ∀ r, 0 ≤ lam r) : (schmidtMarginal lam).PosSemidef := by
  unfold schmidtMarginal
  rw [Matrix.posSemidef_diagonal_iff]
  intro r
  exact Complex.zero_le_real.mpr (hlam r)

/-- The reference matrix in `SourceDominationMatrix` is exactly
`I ⊗ rho_R`. -/
theorem schmidtRightReference_eq_kronecker {d : ℕ} (lam : Fin d → ℝ) :
    schmidtRightReference lam =
      (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ schmidtMarginal lam := by
  ext ⟨r, s⟩ ⟨r', s'⟩
  simp only [schmidtRightReference, schmidtMarginal,
    Matrix.kronecker_apply, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases hrr : r = r' <;> by_cases hss : s = s' <;> simp [hrr, hss]

/-- Maximally mixed matrix on a `d`-dimensional Schmidt support. -/
noncomputable def maximallyMixed (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  (((d : ℂ))⁻¹) • 1

theorem maximallyMixed_posSemidef (d : ℕ) :
    (maximallyMixed d).PosSemidef := by
  unfold maximallyMixed
  have hscalar : (d : ℂ)⁻¹ = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [hscalar]
  exact Matrix.PosSemidef.one.smul
    (Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg d)))

/-- Product reference obtained by applying the averaged Alice channel to
the maximally mixed state and Bob's channel to the Schmidt marginal. -/
noncomputable def channelProductReference {d n m : ℕ}
    (Phi : FiniteKrausChannel K (Fin d) (Fin n))
    (Psi : FiniteKrausChannel L (Fin d) (Fin m))
    (lam : Fin d → ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  Phi.action (maximallyMixed d) ⊗ₖ Psi.action (schmidtMarginal lam)

theorem channelProductReference_posSemidef {d n m : ℕ}
    (Phi : FiniteKrausChannel K (Fin d) (Fin n))
    (Psi : FiniteKrausChannel L (Fin d) (Fin m))
    (lam : Fin d → ℝ) (hlam : ∀ r, 0 ≤ lam r) :
    (channelProductReference Phi Psi lam).PosSemidef := by
  exact (Phi.action_posSemidef (maximallyMixed_posSemidef d)).kronecker
    (Psi.action_posSemidef (schmidtMarginal_posSemidef lam hlam))

theorem action_one_eq_d_smul_action_maximallyMixed {d n : ℕ}
    (hd : 0 < d) (Phi : FiniteKrausChannel K (Fin d) (Fin n)) :
    Phi.action (1 : Matrix (Fin d) (Fin d) ℂ) =
      (d : ℂ) • Phi.action (maximallyMixed d) := by
  rw [← Phi.action_smul]
  congr 1
  unfold maximallyMixed
  rw [smul_smul]
  field_simp [Nat.cast_ne_zero.mpr hd.ne']
  simp

/-- The product channel maps `I ⊗ rho_R` to `d` times the paper's
normalized product reference. -/
theorem tensor_action_schmidtRightReference {d n m : ℕ}
    (hd : 0 < d)
    (Phi : FiniteKrausChannel K (Fin d) (Fin n))
    (Psi : FiniteKrausChannel L (Fin d) (Fin m))
    (lam : Fin d → ℝ) :
    (Phi.tensor Psi).action (schmidtRightReference lam) =
      (d : ℂ) • channelProductReference Phi Psi lam := by
  rw [schmidtRightReference_eq_kronecker,
    tensor_action_kronecker, action_one_eq_d_smul_action_maximallyMixed hd]
  exact Matrix.smul_kronecker (d : ℂ)
    (Phi.action (maximallyMixed d)) (Psi.action (schmidtMarginal lam))

/-- Channel-level source domination: the image of the pure Schmidt state is
bounded by `d²` times the normalized product reference. -/
theorem channel_source_domination {d n m : ℕ}
    (hd : 0 < d) (lam : Fin d → ℝ) (hlam : ∀ r, 0 ≤ lam r)
    (Phi : FiniteKrausChannel K (Fin d) (Fin n))
    (Psi : FiniteKrausChannel L (Fin d) (Fin m)) :
    (((((d : ℝ) ^ 2 : ℝ) : ℂ) • channelProductReference Phi Psi lam) -
      (Phi.tensor Psi).action (schmidtPureMatrix lam)).PosSemidef := by
  have hmap := (Phi.tensor Psi).action_posSemidef
    (source_domination_matrix lam hlam)
  rw [map_sub, map_smul, tensor_action_schmidtRightReference hd] at hmap
  convert hmap using 1
  push_cast
  module

end FiniteKrausChannel

end FRouting
