import CDS.QuantumComplementProtocol
import CDS.QuantumContinuity

/-! Exchange recovery and privacy of a physically implemented CDQS protocol. -/

namespace CDS.Quantum.Complement

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

set_option maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (p : Protocol n)

private theorem kraus_recovered (x y : Input n) :
    (fun X => (p.recover x y).action (∑ k, mirrorKraus p x y k * X * (mirrorKraus p x y k)ᴴ)) =
      p.recovered x y := by
  funext X
  exact congrArg (p.recover x y).action (attained p x y X)

private theorem rebased_replace {I O O' : Type} [Fintype I] [Fintype O] [Fintype O']
    (e : O' ≃ O) (σ : Density O) :
    (fun X : Operator I => (replace σ X).submatrix e e) = replace (Pad.rebaseDensity e σ) := rfl

theorem mirror_privacy (x y : Input n) (ε : ℝ) (hε : 0 ≤ ε)
    (h : DiamondBound (p.recovered x y) id ε) :
    ∃ σ : Density (mirror p (decoder p)).Messages,
      DiamondBound ((mirror p (decoder p)).message x y) (replace σ) (2 * Real.sqrt ε) := by
  have hc : DiamondBound (fun X => (p.recover x y).action
      (∑ k, mirrorKraus p x y k * X * (mirrorKraus p x y k)ᴴ)) id ε := by
    exact (congrArg (fun F => DiamondBound F id ε) (kraus_recovered p x y)).mpr h
  obtain ⟨σ,hs⟩ := Continuity.kraus_privacy (mirrorKraus p x y) (mirrorKraus_complete p x y)
      (p.recover x y) ε hε hc
  refine ⟨Pad.rebaseDensity (envEquiv p) σ, ?_⟩
  have hm := funext (mirror_message p (decoder p) x y)
  have hh := Continuity.rebase_bound (envEquiv p) hs
  rw [← hm,rebased_replace] at hh
  exact hh

private theorem eq_zero_of_traceNorm_le_zero {J : Type} [Fintype J] [DecidableEq J]
    (M : Operator J) (h : traceNorm M ≤ 0) : M = 0 := by
  have hp := (CFC.abs_nonneg M).posSemidef
  have ht := Complex.nonneg_iff.mp hp.trace_nonneg
  have hz : (CFC.abs M).trace = 0 :=
    Complex.ext (le_antisymm h ht.1) ht.2.symm
  have hzero := hp.trace_eq_zero_iff.mp hz
  apply star_mul_self_eq_zero.mp
  rw [← CFC.abs_mul_abs, hzero, zero_mul]

private def bellVec (u : Qubit × Qubit) : ℂ := if u.1 = u.2 then 1 else 0

private def bell : Density (Qubit × Qubit) where
  matrix := (1/2 : ℝ) • Matrix.vecMulVec bellVec (fun i => star (bellVec i))
  positive := Matrix.PosSemidef.smul (Matrix.posSemidef_vecMulVec_self_star _) (by norm_num)
  trace_one := by
    norm_num [Matrix.trace_smul, Matrix.trace, Matrix.diag, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.vecMulVec, bellVec, Complex.real_smul]

private theorem bell_block (i j : Qubit) :
    (fun a b : Qubit => bell.matrix (a,i) (b,j) : Operator Qubit) =
      (1/2 : ℂ) • Matrix.single i j 1 := by
  ext a b
  change bell.matrix (a,i) (b,j) = (1/2 : ℂ) * Matrix.single i j (1 : ℂ) a b
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [bell, bellVec, Matrix.vecMulVec, Matrix.single, Complex.real_smul, smul_eq_mul, Matrix.of_apply]

/-- At zero diamond error, a constant complement is exactly the replacement
on every matrix unit, as witnessed by the two-qubit maximally entangled test. -/
theorem environment_eq_of_zero {E O : Type} [Fintype E] [Fintype O] [DecidableEq E]
    (K : E → Matrix O Qubit ℂ) (σ : Density E)
    (h : DiamondBound (environment K) (replace σ) 0) :
    environment K = replace σ := by
  have H := sub_eq_zero.mp (eq_zero_of_traceNorm_le_zero _ (h 2 bell))
  have block (i j : Qubit) :
      environment K (Matrix.single i j 1) = replace σ (Matrix.single i j 1) := by
    ext a b
    have hh := congrFun (congrFun H (a,i)) (b,j)
    change environment K (fun a b => bell.matrix (a,i) (b,j)) a b =
      replace σ (fun a b => bell.matrix (a,i) (b,j)) a b at hh
    have hb := congrArg (fun (Z : Operator Qubit) =>
      (environment K Z a b, replace σ Z a b)) (bell_block i j)
    have hh' : environment K ((1/2 : ℂ) • Matrix.single i j 1) a b =
        replace σ ((1/2 : ℂ) • Matrix.single i j 1) a b :=
      (congrArg Prod.fst hb).symm.trans (hh.trans (congrArg Prod.snd hb))
    clear hh hb
    simp only [environment, replace, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.smul_apply, smul_eq_mul] at hh' ⊢
    rw [mul_assoc] at hh'
    exact mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) hh'
  funext X
  rw [Matrix.matrix_eq_sum_single X]
  ext a b
  simp only [environment, replace, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum,
    Finset.sum_mul, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hb := congrFun (congrFun (block i j) a) b
  change (K a * Matrix.single i j (1 : ℂ) * (K b)ᴴ).trace =
    (Matrix.single i j (1 : ℂ)).trace * σ.matrix a b at hb
  have hc : Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) := by
    simp [Matrix.smul_single]
  rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul]
  simpa only [smul_eq_mul, mul_assoc] using congrArg (X i j * ·) hb

/-- A perfect CDQS for a predicate yields a perfect CDQS for its complement
at most four times the original total qubit cost plus one. -/
theorem mirror_perfect {f : Input n → Input n → Bool} (h : p.Perfect f) :
    (mirror p (decoder p)).Perfect (fun x y => !(f x y)) := by
  constructor
  · intro x y he
    have hxy : f x y = false := by cases h' : f x y <;> simp_all
    obtain ⟨σ,hσ⟩ := h.2 x y hxy
    exact decoded_private p x y σ hσ
  · intro x y he
    have hxy : f x y = true := by cases h' : f x y <;> simp_all
    have hd := h.1 x y hxy
    have hc : DiamondBound (fun X => (p.recover x y).action
        (∑ k, mirrorKraus p x y k * X * (mirrorKraus p x y k)ᴴ)) id 0 := by
      have hh : DiamondBound (p.recovered x y) id 0 := by
        rw [hd]
        intro r ρ
        simp [traceNorm]
      exact (congrArg (fun F => DiamondBound F id 0) (kraus_recovered p x y)).mpr hh
    obtain ⟨σ,hs⟩ := Continuity.kraus_privacy (mirrorKraus p x y) (mirrorKraus_complete p x y)
      (p.recover x y) 0 le_rfl hc
    have heq := environment_eq_of_zero (mirrorKraus p x y) σ (by simpa using hs)
    refine ⟨Pad.rebaseDensity (envEquiv p) σ, ?_⟩
    funext X
    rw [mirror_message, heq]
    rfl

end
end CDS.Quantum.Complement
