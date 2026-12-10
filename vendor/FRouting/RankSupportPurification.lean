import FRouting.DensityPurification

/-!
# Rank-support purification of a density matrix

The spectral purification can discard every zero-weight environment basis
vector.  Its environment is therefore indexed by the strictly positive
spectral weights.  This file proves that the compressed purification has the
same retained marginal and that the environment cardinality is exactly the
matrix rank of that marginal.
-/

namespace FRouting

open Matrix
open scoped BigOperators ComplexOrder

variable {n : ℕ}

/-- Indices of the strictly positive spectral weights of a density matrix. -/
abbrev purificationRankSupport (rho : DensityMatrix n) :=
  {i : Fin n // 0 < purificationWeights rho i}

/-- A positive spectral index is equivalently a nonzero spectral index. -/
def purificationRankSupportEquivNonzero (rho : DensityMatrix n) :
    purificationRankSupport rho ≃
      {i : Fin n // purificationWeights rho i ≠ 0} where
  toFun i := ⟨i.1, ne_of_gt i.2⟩
  invFun i :=
    ⟨i.1, lt_of_le_of_ne (purificationWeights_nonneg rho i.1)
      (Ne.symm i.2)⟩
  left_inv i := by ext; rfl
  right_inv i := by ext; rfl

/-- The compressed environment has exactly the rank of the marginal. -/
theorem card_purificationRankSupport (rho : DensityMatrix n) :
    Fintype.card (purificationRankSupport rho) = rho.val.rank := by
  calc
    Fintype.card (purificationRankSupport rho) =
        Fintype.card {i : Fin n // purificationWeights rho i ≠ 0} :=
      Fintype.card_congr (purificationRankSupportEquivNonzero rho)
    _ = rho.val.rank := by
      rw [rho.posSemidef.1.rank_eq_card_non_zero_eigs]
      exact Fintype.card_congr (Equiv.refl _)

/-- Schmidt coefficients after restricting to the positive spectral support. -/
noncomputable def rankSupportSchmidtCoefficient
    (rho : DensityMatrix n) (r : purificationRankSupport rho) : ℝ :=
  purificationSchmidtCoefficient rho r.1

theorem rankSupportSchmidtCoefficient_pos
    (rho : DensityMatrix n) (r : purificationRankSupport rho) :
    0 < rankSupportSchmidtCoefficient rho r := by
  exact Real.sqrt_pos.2 r.2

theorem rankSupportSchmidtCoefficient_sq
    (rho : DensityMatrix n) (r : purificationRankSupport rho) :
    (rankSupportSchmidtCoefficient rho r) ^ 2 =
      purificationWeights rho r.1 := by
  exact purificationSchmidtCoefficient_sq rho r.1

theorem sum_rankSupportWeights (rho : DensityMatrix n) :
    ∑ r : purificationRankSupport rho, purificationWeights rho r.1 = 1 := by
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun i : Fin n ↦ 0 < purificationWeights rho i)
    (purificationWeights rho)
  have hzero :
      (∑ r : {i : Fin n // ¬ 0 < purificationWeights rho i},
        purificationWeights rho r.1) = 0 := by
    apply Finset.sum_eq_zero
    intro r _hr
    exact le_antisymm (not_lt.mp r.2)
      (purificationWeights_nonneg rho r.1)
  rw [hzero, add_zero] at hsplit
  exact hsplit.trans (sum_purificationWeights rho)

/-- Every density matrix has nonzero matrix rank. -/
theorem densityMatrix_rank_pos (rho : DensityMatrix n) :
    0 < rho.val.rank := by
  rw [← card_purificationRankSupport, Fintype.card_pos_iff]
  by_contra hempty
  letI : IsEmpty (purificationRankSupport rho) :=
    not_nonempty_iff.mp hempty
  have hsum := sum_rankSupportWeights rho
  simp at hsum

theorem sum_rankSupportSchmidtCoefficient_sq (rho : DensityMatrix n) :
    ∑ r : purificationRankSupport rho,
        (rankSupportSchmidtCoefficient rho r) ^ 2 = 1 := by
  simpa only [rankSupportSchmidtCoefficient_sq] using
    sum_rankSupportWeights rho

/-- The retained Schmidt vectors, obtained by restricting the spectral
eigenvector basis to the positive weights. -/
noncomputable def rankSupportSystemVector
    (rho : DensityMatrix n) (r : purificationRankSupport rho) :
    EuclideanSpace ℂ (Fin n) :=
  rho.posSemidef.1.eigenvectorBasis r.1

/-- The standard environment vectors indexed by the positive support. -/
noncomputable def rankSupportEnvironmentVector
    (rho : DensityMatrix n) (r : purificationRankSupport rho) :
    EuclideanSpace ℂ (purificationRankSupport rho) :=
  EuclideanSpace.basisFun (purificationRankSupport rho) ℂ r

theorem rankSupportSystemVector_orthonormal (rho : DensityMatrix n) :
    Orthonormal ℂ (rankSupportSystemVector rho) := by
  rw [orthonormal_iff_ite]
  intro r s
  change inner ℂ (rho.posSemidef.1.eigenvectorBasis r.1)
      (rho.posSemidef.1.eigenvectorBasis s.1) =
    if r = s then 1 else 0
  rw [orthonormal_iff_ite.mp
    rho.posSemidef.1.eigenvectorBasis.orthonormal r.1 s.1]
  simp only [Subtype.ext_iff]

theorem rankSupportEnvironmentVector_orthonormal (rho : DensityMatrix n) :
    Orthonormal ℂ (rankSupportEnvironmentVector rho) := by
  exact (EuclideanSpace.basisFun
    (purificationRankSupport rho) ℂ).orthonormal

/-- The compressed Schmidt-form purification vector. -/
noncomputable def rankSupportPurificationVector (rho : DensityMatrix n) :
    Fin n × purificationRankSupport rho → ℂ :=
  fun p ↦
    (rankSupportSchmidtCoefficient rho p.2 : ℂ) *
      (purificationEigenvectorUnitary rho : Matrix (Fin n) (Fin n) ℂ)
        p.1 p.2.1

theorem rankSupportPurificationVector_apply
    (rho : DensityMatrix n) (i : Fin n)
    (r : purificationRankSupport rho) :
    rankSupportPurificationVector rho (i, r) =
      (rankSupportSchmidtCoefficient rho r : ℂ) *
        (rankSupportSystemVector rho r : Fin n → ℂ) i := by
  simp [rankSupportPurificationVector, rankSupportSystemVector,
    purificationEigenvectorUnitary]

/-- Explicit Schmidt expansion in the restricted spectral vectors and the
standard environment basis. -/
theorem rankSupportPurificationVector_schmidtExpansion
    (rho : DensityMatrix n) :
    rankSupportPurificationVector rho = fun p ↦
      ∑ r : purificationRankSupport rho,
        (rankSupportSchmidtCoefficient rho r : ℂ) *
          (rankSupportSystemVector rho r : Fin n → ℂ) p.1 *
          (rankSupportEnvironmentVector rho r :
            purificationRankSupport rho → ℂ) p.2 := by
  funext p
  rw [rankSupportPurificationVector_apply]
  simp [rankSupportEnvironmentVector]

/-- The rank-one density operator of the compressed purification. -/
noncomputable def rankSupportPurificationPureMatrix (rho : DensityMatrix n) :
    Matrix (Fin n × purificationRankSupport rho)
      (Fin n × purificationRankSupport rho) ℂ :=
  Matrix.vecMulVec (rankSupportPurificationVector rho)
    (star (rankSupportPurificationVector rho))

theorem rankSupportPurificationPureMatrix_posSemidef
    (rho : DensityMatrix n) :
    (rankSupportPurificationPureMatrix rho).PosSemidef := by
  exact Matrix.posSemidef_vecMulVec_self_star
    (rankSupportPurificationVector rho)

theorem rankSupportPurificationVector_mul_star
    (rho : DensityMatrix n) (i i' : Fin n)
    (r : purificationRankSupport rho) :
    rankSupportPurificationVector rho (i, r) *
        star (rankSupportPurificationVector rho (i', r)) =
      (purificationEigenvectorUnitary rho : Matrix (Fin n) (Fin n) ℂ)
          i r.1 *
        (purificationWeights rho r.1 : ℂ) *
        star ((purificationEigenvectorUnitary rho :
          Matrix (Fin n) (Fin n) ℂ) i' r.1) := by
  unfold rankSupportPurificationVector rankSupportSchmidtCoefficient
    purificationSchmidtCoefficient
  have hsqrt :
      (Real.sqrt (purificationWeights rho r.1) : ℂ) *
          (Real.sqrt (purificationWeights rho r.1) : ℂ) =
        (purificationWeights rho r.1 : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (purificationWeights_nonneg rho r.1)
  have hstar :
      star (Real.sqrt (purificationWeights rho r.1) : ℂ) =
        (Real.sqrt (purificationWeights rho r.1) : ℂ) := by
    rw [← starRingEnd_apply, Complex.conj_ofReal]
  simp only [star_mul]
  rw [hstar]
  ring_nf
  rw [pow_two, hsqrt]
  ac_rfl

/-- Tracing out the rank-sized environment recovers the original density
matrix exactly. -/
theorem environmentPartialTrace_rankSupportPurificationPureMatrix
    (rho : DensityMatrix n) :
    environmentPartialTrace (Fin n) (purificationRankSupport rho)
        (rankSupportPurificationPureMatrix rho) = rho.val := by
  rw [purification_spectral_decomposition rho]
  ext i i'
  let f : Fin n → ℂ := fun r ↦
    (purificationEigenvectorUnitary rho : Matrix (Fin n) (Fin n) ℂ) i r *
      (purificationWeights rho r : ℂ) *
      star ((purificationEigenvectorUnitary rho :
        Matrix (Fin n) (Fin n) ℂ) i' r)
  have hsupport :
      (∑ r : purificationRankSupport rho, f r.1) = ∑ r : Fin n, f r := by
    have hsplit := Fintype.sum_subtype_add_sum_subtype
      (fun r : Fin n ↦ 0 < purificationWeights rho r) f
    have hzero :
        (∑ r : {r : Fin n // ¬ 0 < purificationWeights rho r},
          f r.1) = 0 := by
      apply Finset.sum_eq_zero
      intro r _hr
      have hrzero : purificationWeights rho r.1 = 0 :=
        le_antisymm (not_lt.mp r.2)
          (purificationWeights_nonneg rho r.1)
      simp [f, hrzero]
    rw [hzero, add_zero] at hsplit
    exact hsplit
  have hleft :
      (∑ r : purificationRankSupport rho,
        rankSupportPurificationVector rho (i, r) *
          star (rankSupportPurificationVector rho (i', r))) =
        ∑ r : purificationRankSupport rho, f r.1 := by
    apply Finset.sum_congr rfl
    intro r _hr
    dsimp only [f]
    exact rankSupportPurificationVector_mul_star rho i i' r
  simp only [environmentPartialTrace_apply,
    rankSupportPurificationPureMatrix, Matrix.vecMulVec_apply,
    Pi.star_apply]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  simp only [Matrix.star_apply]
  simpa only [f] using hleft.trans hsupport

/-- The compressed purification matrix has trace one. -/
theorem trace_rankSupportPurificationPureMatrix (rho : DensityMatrix n) :
    (rankSupportPurificationPureMatrix rho).trace = 1 := by
  have hmarg := congrArg Matrix.trace
    (environmentPartialTrace_rankSupportPurificationPureMatrix rho)
  rw [trace_environmentPartialTrace, rho.trace_eq_one] at hmarg
  exact hmarg

/-- The compressed purification vector is normalized. -/
theorem rankSupportPurificationVector_normalized (rho : DensityMatrix n) :
    star (rankSupportPurificationVector rho) ⬝ᵥ
      rankSupportPurificationVector rho = 1 := by
  rw [dotProduct_comm]
  rw [← Matrix.trace_vecMulVec]
  exact trace_rankSupportPurificationPureMatrix rho

/-- The number of positive Schmidt coefficients in the compressed
purification is exactly the rank of its retained marginal. -/
theorem rankSupportSchmidtCard_eq_marginalRank (rho : DensityMatrix n) :
    Fintype.card (purificationRankSupport rho) = rho.val.rank :=
  card_purificationRankSupport rho

end FRouting
