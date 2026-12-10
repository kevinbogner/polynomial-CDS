module

public import CDS.QuantumPad
public import CDS.QuantumAmplify

@[expose] public section

namespace CDS.Quantum.Pad

open Matrix
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder

noncomputable section

def residual (k j : Key) : Operator Qubit := (pauli j)ᴴ * pauli k

theorem residual_unitary (k j : Key) : (residual k j)ᴴ * residual k j = 1 := by
  simp only [residual, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    _ = (pauli k)ᴴ * (pauli j * (pauli j)ᴴ) * pauli k := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [pauli_mul_adjoint, Matrix.mul_one, pauli_adjoint_mul]

theorem undo (k j : Key) (M : Operator Qubit) :
    decipher j (cipher k M) = residual k j * M * (residual k j)ᴴ := by
  simp only [decipher, cipher, residual, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem extend_conjugation {R : Type} [Fintype R] [DecidableEq R]
    (U : Operator Qubit) (M : Operator (Qubit × R)) :
    withReference (fun X => U * X * Uᴴ) M = (U ⊗ₖ 1) * M * (U ⊗ₖ (1 : Operator R))ᴴ := by
  ext ⟨i,r⟩ ⟨j,s⟩
  simp [withReference, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul, apply_ite]
  have he (v : Qubit) : (U * (show Operator Qubit from fun a b => M (a,r) (b,s))) i v =
      ∑ a, U i a * M (a,r) (v,s) := Matrix.mul_apply
  rw [he 0, he 1]
  simp [Fin.sum_univ_two]

theorem extend_residual {R : Type} [Fintype R] [DecidableEq R]
    (k j : Key) (ρ : Density (Qubit × R)) :
    ∃ σ : Density (Qubit × R), σ.matrix = withReference (fun M => decipher j (cipher k M)) ρ.matrix := by
  let V := residual k j ⊗ₖ (1 : Operator R)
  have hV : Vᴴ * V = 1 := by
    simp [V, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, residual_unitary]
  refine ⟨⟨V * ρ.matrix * Vᴴ, ρ.positive.mul_mul_conjTranspose_same V, ?_⟩, ?_⟩
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, ρ.trace_one]
  · simp_rw [undo]
    exact (extend_conjugation _ _).symm

/-- A distribution on the actual key and the referee's guess. -/
def keyRecovery (w : Key × Key → ℝ) (M : Operator Qubit) : Operator Qubit :=
  ∑ e, (w e : ℂ) • decipher e.2 (cipher e.1 M)

theorem weighted_reference {R : Type} (w : Key × Key → ℝ) (ρ : Operator (Qubit × R)) :
    withReference (keyRecovery w) ρ = ∑ e : Key × Key,
      (w e : ℂ) • withReference (fun M => decipher e.2 (cipher e.1 M)) ρ := by
  ext i j
  simp only [withReference, keyRecovery, Matrix.sum_apply, Matrix.smul_apply]

/-- An incorrect Pauli decryption with probability `δ` incurs raw diamond
error at most `2δ`, including for inputs entangled with the reference. -/
theorem keyRecovery_diamond (w : Key × Key → ℝ) (wpos : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) :
    DiamondBound (keyRecovery w) id (2 * ∑ i : Key × Key, if i.1 = i.2 then 0 else w i) := by
  intro r ρ
  have refId : withReference id ρ.matrix = ρ.matrix := rfl
  let S (i : Key × Key) := withReference (fun M => decipher i.2 (cipher i.1 M)) ρ.matrix
  have ht : ∑ i, (w i : ℂ) = 1 := by exact_mod_cast total
  have hsub : withReference (keyRecovery w) ρ.matrix - withReference id ρ.matrix =
      ∑ i, (w i : ℂ) • (S i - ρ.matrix) := by
    rw [weighted_reference, refId]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ht, one_smul, S]
  rw [hsub, Coset.traceNorm_eq_matrixTraceNorm, Finset.mul_sum]
  calc
    _ ≤ _ := Coset.matrixTraceNorm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨⟨a,b⟩,⟨u,v⟩⟩ := i
      by_cases he : (a,b) = (u,v)
      · cases he
        have hs : S ((a,b),(a,b)) = ρ.matrix := by
          ext i j
          exact congrFun (congrFun (decipher_cipher (a,b) (fun u v => ρ.matrix (u,i.2) (v,j.2))) i.1) j.1
        simp [hs]
      · simp only [he, ite_false, Coset.matrixTraceNorm_smul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (wpos _)]
        have ⟨σ,hσ⟩ := extend_residual (a,b) (u,v) ρ
        change w _ * Coset.matrixTraceNorm
          (withReference (fun M => decipher (u,v) (cipher (a,b) M)) ρ.matrix - ρ.matrix) ≤ _
        rw [← hσ]
        have hle := Coset.matrixTraceNorm_sub_le σ.matrix ρ.matrix
        rw [Coset.matrixTraceNorm_density, Coset.matrixTraceNorm_density] at hle
        linarith [mul_le_mul_of_nonneg_left hle (wpos ((a,b),(u,v)))]

end
end CDS.Quantum.Pad
