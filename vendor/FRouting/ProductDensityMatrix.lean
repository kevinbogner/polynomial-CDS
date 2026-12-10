import FRouting.SchmidtChannelOutput

/-!
# Product-indexed channel outputs as density matrices

The analytic density-matrix interface is indexed by `Fin k`, while the
channel algebra naturally uses a product basis.  This file reindexes product
matrices along `finProdFinEquiv`, proves that positivity and trace are
preserved, and bundles the Schmidt-resource outputs and product reference as
density matrices.
-/

namespace FRouting

open Matrix
open scoped BigOperators ComplexOrder Kronecker

/-- Reindex a matrix on `Fin n × Fin m` as a matrix on `Fin (n*m)`. -/
noncomputable def reindexProductMatrix {n m : ℕ}
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) :
    Matrix (Fin (n * m)) (Fin (n * m)) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv A

theorem trace_reindexProductMatrix {n m : ℕ}
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) :
    (reindexProductMatrix A).trace = A.trace := by
  rw [reindexProductMatrix, Matrix.reindex_apply, Matrix.trace, Matrix.trace]
  exact Equiv.sum_comp finProdFinEquiv.symm (fun p ↦ A p p)

theorem posSemidef_reindexProductMatrix {n m : ℕ}
    {A : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ}
    (hA : A.PosSemidef) : (reindexProductMatrix A).PosSemidef := by
  unfold reindexProductMatrix
  rw [Matrix.reindex_apply]
  exact hA.submatrix finProdFinEquiv.symm

/-- Bundle a positive trace-one product-indexed matrix as a density matrix. -/
noncomputable def densityOfProductMatrix {n m : ℕ}
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ)
    (hA : A.PosSemidef) (htrace : A.trace = 1) : DensityMatrix (n * m) where
  val := reindexProductMatrix A
  posSemidef := posSemidef_reindexProductMatrix hA
  trace_eq_one := (trace_reindexProductMatrix A).trans htrace

theorem schmidtPureMatrix_posSemidef {d : ℕ} (lam : Fin d → ℝ) :
    (schmidtPureMatrix lam).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (schmidtVector lam)

theorem trace_schmidtPureMatrix {d : ℕ} (lam : Fin d → ℝ)
    (hlam : ∀ r, 0 ≤ lam r) :
    (schmidtPureMatrix lam).trace = ∑ r, (lam r : ℂ) := by
  rw [schmidtPureMatrix, Matrix.trace_vecMulVec, dotProduct,
    Fintype.sum_prod_type]
  simp only [schmidtVector]
  apply Finset.sum_congr rfl
  intro r _hr
  rw [Finset.sum_eq_single r]
  · simp only [Pi.star_apply, schmidtVector, if_pos]
    rw [← starRingEnd_apply, Complex.conj_ofReal]
    norm_cast
    exact Real.mul_self_sqrt (hlam r)
  · intro s _hs hsr
    simp [Ne.symm hsr]
  · intro hr
    exact (hr (Finset.mem_univ r)).elim

namespace FiniteKrausChannel

universe uK uL

variable {K : Type uK} [Fintype K]
variable {L : Type uL} [Fintype L]

theorem trace_maximallyMixed (d : ℕ) (hd : 0 < d) :
    (maximallyMixed d).trace = 1 := by
  rw [maximallyMixed, Matrix.trace_smul, Matrix.trace_one]
  simp only [Fintype.card_fin]
  change (d : ℂ)⁻¹ * (d : ℂ) = 1
  field_simp [Nat.cast_ne_zero.mpr hd.ne']

theorem trace_schmidtMarginal {d : ℕ} (lam : Fin d → ℝ) :
    (schmidtMarginal lam).trace = ∑ r, (lam r : ℂ) := by
  simp [schmidtMarginal, Matrix.trace_diagonal]

/-- Output state obtained by applying two local channels to the Schmidt
pure state, bundled after product-basis reindexing. -/
noncomputable def schmidtChannelOutputDensity {d n m : ℕ}
    (lam : Fin d → ℝ) (hlam : ∀ r, 0 ≤ lam r)
    (hlamSum : ∑ r, lam r = 1)
    (Phi : FiniteKrausChannel K (Fin d) (Fin n))
    (Psi : FiniteKrausChannel L (Fin d) (Fin m)) : DensityMatrix (n * m) :=
  densityOfProductMatrix
    ((Phi.tensor Psi).action (schmidtPureMatrix lam))
    ((Phi.tensor Psi).action_posSemidef (schmidtPureMatrix_posSemidef lam))
    (by
      rw [(Phi.tensor Psi).trace_action, trace_schmidtPureMatrix lam hlam]
      exact_mod_cast hlamSum)

/-- The product reference is a density matrix when the Schmidt weights form
a probability distribution and `d` is nonzero. -/
noncomputable def channelProductReferenceDensity {d n m : ℕ}
    (hd : 0 < d) (lam : Fin d → ℝ) (hlam : ∀ r, 0 ≤ lam r)
    (hlamSum : ∑ r, lam r = 1)
    (Phi : FiniteKrausChannel K (Fin d) (Fin n))
    (Psi : FiniteKrausChannel L (Fin d) (Fin m)) : DensityMatrix (n * m) :=
  densityOfProductMatrix (channelProductReference Phi Psi lam)
    (channelProductReference_posSemidef Phi Psi lam hlam)
    (by
      unfold channelProductReference
      rw [Matrix.trace_kronecker, Phi.trace_action, Psi.trace_action,
        trace_maximallyMixed d hd, trace_schmidtMarginal]
      norm_num
      exact_mod_cast hlamSum)

end FiniteKrausChannel

end FRouting
