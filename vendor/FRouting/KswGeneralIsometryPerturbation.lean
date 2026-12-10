import FRouting.KswIsometryPerturbation
import FRouting.KswTraceDistance

/-!
# Isometry perturbation through an arbitrary finite intermediate space

The existing perturbation estimate is stated with a standard `Fin` output
basis.  This module transfers it across an arbitrary finite basis and then
postcomposes by a channel.
-/

namespace FRouting.FiniteKrausChannel

open Matrix
open scoped Matrix.Norms.L2Operator

universe uO uT

/-- Postcomposition cannot increase the full diamond-error estimate induced
by the Euclidean distance between two isometries, even when their common
output basis is an arbitrary finite type. -/
theorem fullDiamondErrorAtMost_postcomp_ofIsometries
    {O : Type uO} [Fintype O] [DecidableEq O]
    {T : Type uT} [Fintype T] {n p : ℕ}
    (Theta : FiniteKrausChannel T O (Fin p))
    (V W : Matrix O (Fin n) ℂ)
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) :
    FullDiamondErrorAtMost (Theta.comp (ofIsometry V hV))
      (Theta.comp (ofIsometry W hW)) (2 * ‖V - W‖) := by
  classical
  let e : O ≃ Fin (Fintype.card O) := Fintype.equivFin O
  let U : Matrix (Fin (Fintype.card O)) O ℂ := equivalenceIsometry e
  let RV : Matrix (Fin (Fintype.card O)) (Fin n) ℂ := U * V
  let RW : Matrix (Fin (Fintype.card O)) (Fin n) ℂ := U * W
  have hU : Uᴴ * U = 1 := equivalenceIsometry_conjTranspose_mul e
  have hRV : RVᴴ * RV = 1 := by
    simp only [RV, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U V, hU, Matrix.one_mul, hV]
  have hRW : RWᴴ * RW = 1 := by
    simp only [RW, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U W, hU, Matrix.one_mul, hW]
  have hnorm : ‖RV - RW‖ ≤ ‖V - W‖ := by
    have hUnorm : ‖U‖ ≤ 1 :=
      FRouting.l2_opNorm_le_one_of_conjTranspose_mul U hU
    have hsub : RV - RW = U * (V - W) := by
      simp only [RV, RW, Matrix.mul_sub]
    rw [hsub]
    calc
      ‖U * (V - W)‖ ≤ ‖U‖ * ‖V - W‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖V - W‖ :=
        mul_le_mul_of_nonneg_right hUnorm (norm_nonneg _)
      _ = ‖V - W‖ := one_mul _
  have hbase : FullDiamondErrorAtMost
      (ofIsometry RV hRV) (ofIsometry RW hRW) (2 * ‖V - W‖) := by
    have hsmall := fullDiamondErrorAtMost_ofIsometries RV RW hRV hRW
    constructor
    · intro rho
      exact (hsmall.1 rho).trans
        (mul_le_mul_of_nonneg_left hnorm (by norm_num))
    · intro referenceDim href rho
      exact (hsmall.2 referenceDim href rho).trans
        (mul_le_mul_of_nonneg_left hnorm (by norm_num))
  let C : FiniteKrausChannel (Fin 1 × T)
      (Fin (Fintype.card O)) (Fin p) := Theta.comp (reindex e.symm)
  have hpost := fullDiamondErrorAtMost_postcomp C
    (ofIsometry RV hRV) (ofIsometry RW hRW) hbase
  have hRVaction (M : Matrix (Fin n) (Fin n) ℂ) :
      (ofIsometry RV hRV).action M =
        ((reindex e).comp (ofIsometry V hV)).action M := by
    have hRVmatrix : RV = Matrix.reindex e (Equiv.refl (Fin n)) V := by
      ext i j
      simp only [RV, U, equivalenceIsometry, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single (e.symm i)]
      · simp
      · intro x _hx hne
        have hi : i ≠ e x := by
          intro hie
          apply hne
          exact e.injective ((e.apply_symm_apply i).trans hie).symm
        simp [hi]
      · intro hi
        exact (hi (Finset.mem_univ _)).elim
    rw [comp_action, reindex_action, ofIsometry_action, ofIsometry_action]
    rw [hRVmatrix]
    ext i j
    rfl
  have hRWaction (M : Matrix (Fin n) (Fin n) ℂ) :
      (ofIsometry RW hRW).action M =
        ((reindex e).comp (ofIsometry W hW)).action M := by
    have hRWmatrix : RW = Matrix.reindex e (Equiv.refl (Fin n)) W := by
      ext i j
      simp only [RW, U, equivalenceIsometry, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single (e.symm i)]
      · simp
      · intro x _hx hne
        have hi : i ≠ e x := by
          intro hie
          apply hne
          exact e.injective ((e.apply_symm_apply i).trans hie).symm
        simp [hi]
      · intro hi
        exact (hi (Finset.mem_univ _)).elim
    rw [comp_action, reindex_action, ofIsometry_action, ofIsometry_action]
    rw [hRWmatrix]
    ext i j
    rfl
  apply fullDiamondErrorAtMost_congr_action
    (C.comp (ofIsometry RV hRV))
    (Theta.comp (ofIsometry V hV))
    (C.comp (ofIsometry RW hRW))
    (Theta.comp (ofIsometry W hW))
  · intro M
    simp only [comp_action, C]
    rw [hRVaction]
    simp only [comp_action]
    rw [reindex_action, reindex_action]
    apply congrArg Theta.action
    ext i j
    simp [Matrix.reindex_apply]
  · intro M
    simp only [comp_action, C]
    rw [hRWaction]
    simp only [comp_action]
    rw [reindex_action, reindex_action]
    apply congrArg Theta.action
    ext i j
    simp [Matrix.reindex_apply]
  · exact hpost

end FRouting.FiniteKrausChannel
