import FRouting.DensityPurification

/-!
# Finite constant channels

This file constructs the channel that discards a finite input and prepares an
arbitrary supplied density matrix.  Its Kraus operators combine a basis bra
on the discarded input with one environment slice of the canonical spectral
purification of the output state.
-/

namespace FRouting

open Matrix
open scoped BigOperators ComplexOrder

namespace FiniteKrausChannel

variable {n m : ℕ}

/-- One Kraus operator for the constant channel.  The first index selects the
discarded input basis vector, and the second selects a purification slice of
the prepared state. -/
noncomputable def constantKraus (sigma : DensityMatrix m)
    (p : Fin n × Fin m) : Matrix (Fin m) (Fin n) ℂ :=
  fun o i ↦
    if i = p.1 then purificationVector sigma (o, p.2) else 0

private theorem constantKraus_completeness (n : ℕ)
    (sigma : DensityMatrix m) :
    ∑ p : Fin n × Fin m,
      (constantKraus sigma p)ᴴ * constantKraus sigma p = 1 := by
  classical
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, constantKraus, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    rw [Finset.sum_eq_single i]
    · simp only [if_true]
      rw [Finset.sum_comm]
      rw [← Fintype.sum_prod_type (fun p : Fin m × Fin m ↦
          star (purificationVector sigma p) * purificationVector sigma p)]
      simpa [dotProduct] using purificationVector_normalized sigma
    · intro k _hk hki
      have hik : i ≠ k := Ne.symm hki
      simp [hik]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro k _hk
    by_cases hik : i = k
    · have hjk : j ≠ k := by
        intro hjk
        exact hij (hik.trans hjk.symm)
      simp [hik, hjk]
    · simp [hik]

/-- The finite channel that discards an `n`-dimensional input and prepares
`sigma`. -/
noncomputable def constant (sigma : DensityMatrix m) :
  FiniteKrausChannel (Fin n × Fin m) (Fin n) (Fin m) where
  kraus := constantKraus sigma
  completeness := constantKraus_completeness n sigma

@[simp]
theorem constant_kraus (sigma : DensityMatrix m) (p : Fin n × Fin m) :
    (constant (n := n) sigma).kraus p = constantKraus sigma p := rfl

/-- A constant channel sends every matrix to its trace times the prepared
state. -/
theorem constant_action (sigma : DensityMatrix m)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (constant sigma).action X = X.trace • sigma.val := by
  classical
  ext o o'
  rw [action_apply]
  simp only [Matrix.sum_apply, constant_kraus, Matrix.smul_apply,
    smul_eq_mul]
  rw [Fintype.sum_prod_type]
  have hterm (i : Fin n) (e : Fin m) :
      (constantKraus sigma (i, e) * X *
          (constantKraus sigma (i, e))ᴴ) o o' =
        purificationVector sigma (o, e) * X i i *
          star (purificationVector sigma (o', e)) := by
    simp [Matrix.mul_apply, constantKraus]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _hj hji
      simp [hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simp_rw [hterm]
  have hmarg := congrFun (congrFun
    (environmentPartialTrace_purificationPureMatrix sigma) o) o'
  simp only [environmentPartialTrace_apply, purificationPureMatrix,
    Matrix.vecMulVec_apply, Pi.star_apply] at hmarg
  rw [Matrix.trace]
  calc
    (∑ i, ∑ e,
        purificationVector sigma (o, e) * X i i *
          star (purificationVector sigma (o', e))) =
        ∑ i, X i i *
          ∑ e, purificationVector sigma (o, e) *
            star (purificationVector sigma (o', e)) := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _he
      ring
    _ = (∑ i, X i i) * sigma.val o o' := by
      rw [hmarg, Finset.sum_mul]
    _ = _ := rfl

private theorem densityMatrix_ext_constant
    {rho sigma : DensityMatrix m} (h : rho.val = sigma.val) :
    rho = sigma := by
  cases rho with
  | mk rho hpos htrace =>
      cases sigma with
      | mk sigma hpos' htrace' =>
          simp only at h
          subst sigma
          rfl

/-- On bundled density matrices, the constant channel outputs exactly the
supplied state. -/
@[simp]
theorem constant_mapDensity (sigma : DensityMatrix m)
    (rho : DensityMatrix n) :
    (constant sigma).mapDensity rho = sigma := by
  apply densityMatrix_ext_constant
  rw [mapDensity_val, constant_action, rho.trace_eq_one, one_smul]

end FiniteKrausChannel

end FRouting
