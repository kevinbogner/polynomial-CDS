import CDS.QuantumPadEncode

/-! Complete dephasing preserves both classical basis inputs. Acting on
one half of a Bell pair exhibits raw trace-norm error one. -/

namespace CDS.Quantum.Sanity
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators

noncomputable section

/-- Measure the computational basis and send the measured basis state. -/
def dephase : Channel Qubit Qubit := Pad.classicalChannel id

theorem dephase_basis (i : Qubit) :
    dephase.action (Pad.basisProjector i) = Pad.basisProjector i :=
  Pad.classical_projector id i

theorem dephase_entry (M : Operator Qubit) (i j : Qubit) :
    dephase.action M i j = if i = j then M i j else 0 := by
  rw [dephase, Pad.classicalChannel, Pad.ofKraus_action]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, Pad.classicalKraus, Matrix.single_apply]

private def bellColumn (i : Qubit × Qubit) : ℂ := if i.1 = i.2 then 1 else 0

/-- The state of (|00⟩ + |11⟩)/√2, with the second qubit held as reference. -/
def bell : Density (Qubit × Qubit) where
  matrix := (1/2 : ℝ) • Matrix.vecMulVec bellColumn (star bellColumn)
  positive := (Matrix.posSemidef_vecMulVec_self_star bellColumn).smul (by norm_num)
  trace_one := by
    norm_num [Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.vecMulVec,
      bellColumn, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.real_smul]

private def bellWeight (i : Qubit × Qubit) : ℂ := if i.1 = i.2 then 1/2 else 0

/-- Removing the Bell coherences has two singular values, both equal to 1/2. -/
theorem bell_dephasing_error :
    traceNorm (withReference dephase.action bell.matrix - withReference id bell.matrix) = 1 := by
  let E := withReference dephase.action bell.matrix - withReference id bell.matrix
  let D := Matrix.diagonal bellWeight
  have hp : D.PosSemidef := Matrix.PosSemidef.diagonal (by
    intro i
    unfold bellWeight
    split_ifs
    · change (0 : ℂ) ≤ 1/2
      simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
        (Complex.zero_le_real.mpr (show (0:ℝ) ≤ 1/2 by norm_num))
    · exact le_rfl)
  have entry (i j : Qubit × Qubit) :
      E i j = (if i.1 = j.1 then bell.matrix i j else 0) - bell.matrix i j := by
    change dephase.action (fun a b => bell.matrix (a,i.2) (b,j.2)) i.1 j.1 -
      bell.matrix i j = _
    exact congrArg (fun z : ℂ => z - bell.matrix i j)
      (dephase_entry (fun a b : Qubit => bell.matrix (a,i.2) (b,j.2)) i.1 j.1)
  have he : CFC.abs E = D := by
    unfold CFC.abs
    apply (CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) hp.nonneg).2
    change D * D = Eᴴ * E
    have star_two : (starRingEnd ℂ) 2 = 2 := by
      exact map_ofNat _ _
    ext ⟨i,r⟩ ⟨j,s⟩
    fin_cases i <;> fin_cases r <;> fin_cases j <;> fin_cases s <;>
      norm_num [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, entry, bell, bellColumn,
        star_two, bellWeight, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.vecMulVec, Complex.real_smul]
  change (CFC.abs E).trace.re = _
  rw [he]
  norm_num [D, Matrix.trace_diagonal, bellWeight, Matrix.trace, Matrix.diag,
    Fintype.sum_prod_type, Fin.sum_univ_two]

theorem diamond_dephase_ge_one {ε : ℝ} (h : DiamondBound dephase.action id ε) : 1 ≤ ε := by
  simpa only [bell_dephasing_error] using h 2 bell

end
end CDS.Quantum.Sanity
