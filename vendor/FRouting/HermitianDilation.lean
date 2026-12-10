import FRouting.KswInformationDisturbance

/-!
# Hermitian dilation and trace norm on arbitrary complex matrices

The Hermitian block matrix with off-diagonal blocks `A` and `Aᴴ` extends
the spectral trace norm to arbitrary matrices in the unhalved convention.
-/

namespace FRouting

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n m : ℕ}

/-- Hermitian dilation, in the standard finite sum basis. -/
def hermitianDilation (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n+n)) (Fin (n+n)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 A Aᴴ 0)

theorem hermitianDilation_isHermitian (A : Matrix (Fin n) (Fin n) ℂ) :
    (hermitianDilation A).IsHermitian := by
  exact (Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero rfl
    Matrix.isHermitian_zero).submatrix finSumFinEquiv.symm

/-- The full trace norm of an arbitrary complex matrix through its
Hermitian dilation; no factor one-half is applied to state distances. -/
noncomputable def complexTraceNorm (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (1/2) * hermitianTraceNorm (hermitianDilation A) (hermitianDilation_isHermitian A)

theorem complexTraceNorm_nonneg (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ complexTraceNorm A :=
  mul_nonneg (by norm_num) (hermitianTraceNorm_nonneg _ _)

private theorem trace_reindex {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (A : Matrix I I ℂ) : (Matrix.reindex e e A).trace = A.trace := by
  exact e.symm.sum_comp (fun i ↦ A i i)

private theorem reindex_mul {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (A B : Matrix I I ℂ) :
    Matrix.reindex e e (A*B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  exact (Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm).symm

private theorem blockDiagonal_posSemidef
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨T, hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [Matrix.star_eq_conjTranspose] at hS hT
  have h := Matrix.posSemidef_conjTranspose_mul_self (Matrix.fromBlocks S 0 0 T)
  simpa only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, ← hS, ← hT] using h

/-- The spectral norm is the trace of the positive absolute-value matrix. -/
theorem hermitianTraceNorm_eq_trace_abs
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    hermitianTraceNorm A hA = (CFC.abs A).trace.re := by
  rw [CFC.abs_eq_cfc_norm A, hA.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal,
    Complex.re_sum]
  rfl

private theorem abs_hermitianDilation
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    CFC.abs (hermitianDilation A) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (CFC.abs A) 0 0 (CFC.abs A)) := by
  let B := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (CFC.abs A) 0 0 (CFC.abs A))
  have hB : B.PosSemidef :=
    (blockDiagonal_posSemidef (CFC.abs A) (CFC.abs A)
      (CFC.abs_nonneg A).posSemidef (CFC.abs_nonneg A).posSemidef).submatrix finSumFinEquiv.symm
  apply CFC.sqrt_unique (hb := hB.nonneg)
  change B * B = star (hermitianDilation A) * hermitianDilation A
  rw [(hermitianDilation_isHermitian A).star_eq]
  dsimp only [B, hermitianDilation]
  rw [← reindex_mul, ← reindex_mul]
  congr 1
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, CFC.abs_mul_abs, Matrix.star_eq_conjTranspose, hA.eq]

/-- The extension agrees exactly with the existing Hermitian trace norm. -/
theorem complexTraceNorm_eq_hermitianTraceNorm
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    complexTraceNorm A = hermitianTraceNorm A hA := by
  rw [complexTraceNorm, hermitianTraceNorm_eq_trace_abs,
    abs_hermitianDilation A hA, trace_reindex, hermitianTraceNorm_eq_trace_abs]
  have htrace : (Matrix.fromBlocks (CFC.abs A) 0 0 (CFC.abs A)).trace =
      (CFC.abs A).trace + (CFC.abs A).trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [htrace, Complex.add_re]
  ring

/-- Reindexing commutes with Hermitian dilation, using the corresponding
equivalence on the two copies of the basis. -/
theorem hermitianDilation_reindex
    (e : Fin n ≃ Fin m) (A : Matrix (Fin n) (Fin n) ℂ) :
    hermitianDilation (Matrix.reindex e e A) =
      Matrix.reindex
        (finSumFinEquiv.symm.trans ((Equiv.sumCongr e e).trans finSumFinEquiv))
        (finSumFinEquiv.symm.trans ((Equiv.sumCongr e e).trans finSumFinEquiv))
        (hermitianDilation A) := by
  ext a b
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  simp only [hermitianDilation, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply]
  cases a <;> cases b <;> rfl

/-- Arbitrary-matrix trace norm is independent of finite basis enumeration. -/
theorem complexTraceNorm_reindex
    (e : Fin n ≃ Fin m) (A : Matrix (Fin n) (Fin n) ℂ) :
    complexTraceNorm (Matrix.reindex e e A) = complexTraceNorm A := by
  unfold complexTraceNorm
  congr 1
  have h := KswInformationDisturbance.hermitianTraceNorm_reindex
    (finSumFinEquiv.symm.trans ((Equiv.sumCongr e e).trans finSumFinEquiv))
    (hermitianDilation A) (hermitianDilation_isHermitian A)
  simpa only [← hermitianDilation_reindex] using h

private theorem trace_sqrt
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    (CFC.sqrt A).trace = ∑ i, (Real.sqrt (hA.1.eigenvalues i) : ℂ) := by
  rw [CFC.sqrt_eq_real_sqrt A hA.nonneg, cfcₙ_eq_cfc (hf0 := by simp),
    hA.1.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal]
  rfl

/-- The two positive square roots associated with `A` and `Aᴴ` have equal
trace, by equality of the characteristic polynomials of `AAᴴ` and `AᴴA`. -/
theorem trace_abs_conjTranspose (A : Matrix (Fin n) (Fin n) ℂ) :
    (CFC.abs Aᴴ).trace = (CFC.abs A).trace := by
  have hleft := Matrix.posSemidef_self_mul_conjTranspose A
  have hright := Matrix.posSemidef_conjTranspose_mul_self A
  have heigen : hleft.1.eigenvalues = hright.1.eigenvalues :=
    (hleft.1.eigenvalues_eq_eigenvalues_iff hright.1).2 (Matrix.charpoly_mul_comm A Aᴴ)
  simp only [CFC.abs, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [trace_sqrt _ hleft, trace_sqrt _ hright, heigen]

private theorem abs_hermitianDilation_general
    (A : Matrix (Fin n) (Fin n) ℂ) :
    CFC.abs (hermitianDilation A) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (CFC.abs Aᴴ) 0 0 (CFC.abs A)) := by
  let B := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (CFC.abs Aᴴ) 0 0 (CFC.abs A))
  have hB : B.PosSemidef :=
    (blockDiagonal_posSemidef (CFC.abs Aᴴ) (CFC.abs A)
      (CFC.abs_nonneg Aᴴ).posSemidef (CFC.abs_nonneg A).posSemidef).submatrix finSumFinEquiv.symm
  apply CFC.sqrt_unique (hb := hB.nonneg)
  change B * B = star (hermitianDilation A) * hermitianDilation A
  rw [(hermitianDilation_isHermitian A).star_eq]
  dsimp only [B, hermitianDilation]
  rw [← reindex_mul, ← reindex_mul]
  congr 1
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, CFC.abs_mul_abs, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]

/-- The arbitrary-matrix trace norm is the real trace of the positive
absolute-value matrix. -/
theorem complexTraceNorm_eq_trace_abs (A : Matrix (Fin n) (Fin n) ℂ) :
    complexTraceNorm A = (CFC.abs A).trace.re := by
  rw [complexTraceNorm, hermitianTraceNorm_eq_trace_abs,
    abs_hermitianDilation_general, trace_reindex]
  have htrace : (Matrix.fromBlocks (CFC.abs Aᴴ) 0 0 (CFC.abs A)).trace =
      (CFC.abs Aᴴ).trace + (CFC.abs A).trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [htrace, trace_abs_conjTranspose, Complex.add_re]
  ring

/-- The dilation definition is exactly the conventional trace norm
`Tr sqrt(Aᴴ A)` on every complex matrix. -/
theorem complexTraceNorm_eq_trace_sqrt (A : Matrix (Fin n) (Fin n) ℂ) :
    complexTraceNorm A = (CFC.sqrt (Aᴴ * A)).trace.re := by
  rw [complexTraceNorm_eq_trace_abs, CFC.abs, Matrix.star_eq_conjTranspose]

end FRouting
