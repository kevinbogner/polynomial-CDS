module

public import Mathlib

@[expose] public section

/-! Finite matrix trace norm estimates for independent copies of a message.
The duality proof comes from the repository's `FRouting.TraceNormPairing`
and the tensor proof from `harness2/trc1/TensorMatrices.lean`. -/

namespace CDS.Quantum.Coset

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace Kronecker

/-- A matrix whose columns form an isometry has induced Euclidean operator
norm at most one. -/
theorem l2_opNorm_le_one_of_conjTranspose_mul {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) :
    ‖V‖ ≤ 1 := by
  have hsquare : ‖V‖ * ‖V‖ = ‖(1 : Matrix n n ℂ)‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hV]
  have hone : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    let T := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := n)
      (n := n)).trans LinearMap.toContinuousLinearMap
        (1 : Matrix n n ℂ)
    have hT : T = ContinuousLinearMap.id ℂ
        (EuclideanSpace ℂ n) := by
      ext x
      simp [T, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    change ‖T‖ ≤ 1
    rw [hT]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg V]

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- The full trace norm, or sum of the singular values. -/
noncomputable def matrixTraceNorm (A : Matrix X Y ℂ) : ℝ :=
  (CFC.sqrt (Aᴴ * A)).trace.re

private theorem matrixTraceNorm_eq_sum_sqrt_eigenvalues (A : Matrix X Y ℂ) :
    matrixTraceNorm A =
      ∑ i, Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues i) := by
  let hA := Matrix.posSemidef_conjTranspose_mul_self A
  rw [matrixTraceNorm, CFC.sqrt_eq_real_sqrt _ hA.nonneg, cfcₙ_eq_cfc (hf0 := by simp),
    hA.1.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  rfl

theorem matrixTraceNorm_nonneg (A : Matrix X Y ℂ) : 0 ≤ matrixTraceNorm A := by
  rw [matrixTraceNorm_eq_sum_sqrt_eigenvalues]
  positivity

private theorem trace_conjTranspose_mul_unitary_right (U A : Matrix X Y ℂ)
    (V : Matrix.unitaryGroup Y ℂ) :
    ((U * (V : Matrix Y Y ℂ))ᴴ * (A * (V : Matrix Y Y ℂ))).trace = (Uᴴ * A).trace := by
  have hV : (V : Matrix Y Y ℂ) * (V : Matrix Y Y ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self V
  calc
    _ = ((V : Matrix Y Y ℂ)ᴴ * ((Uᴴ * A) * V.val)).trace := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hV, Matrix.mul_one]

private theorem gram_mul_eigenvectors (A : Matrix X Y ℂ) (h : (Aᴴ * A).IsHermitian) :
    let V : Matrix Y Y ℂ := h.eigenvectorUnitary
    (A * V)ᴴ * (A * V) = Matrix.diagonal (fun i ↦ (h.eigenvalues i : ℂ)) := by
  intro V
  have hd :
      Vᴴ * (Aᴴ * A) * V = Matrix.diagonal (fun i ↦ (h.eigenvalues i : ℂ)) := by
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, RCLike.ofReal_eq_complex_ofReal, Function.comp_def, V] using
      h.conjStarAlgAut_star_eigenvectorUnitary
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hd

omit [Fintype Y] [DecidableEq Y] in
private theorem col_norm_sq (A : Matrix X Y ℂ) (i : Y) :
    ‖(WithLp.toLp 2 (A.col i) : EuclideanSpace ℂ X)‖ ^ 2 =
      ((Aᴴ * A) i i).re := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  change ‖A k i‖ ^ 2 = ((star (A k i)) * (A k i)).re
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private theorem col_norm_le_opNorm (A : Matrix X Y ℂ) (i : Y) :
    ‖(WithLp.toLp 2 (A.col i) : EuclideanSpace ℂ X)‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ Y := WithLp.toLp 2 (Pi.single i 1)
  have he : ‖e‖ = 1 := by
    simp [e, PiLp.toLp_single]
  simpa [e, he, Matrix.mulVec_single_one] using Matrix.l2_opNorm_mulVec A e

omit [Fintype Y] [DecidableEq Y] in
private theorem norm_gram_pairing_diagonal_le (U A : Matrix X Y ℂ) (i : Y) :
    ‖(Uᴴ * A) i i‖ ≤
      ‖(WithLp.toLp 2 (U.col i) : EuclideanSpace ℂ X)‖ *
      ‖(WithLp.toLp 2 (A.col i) : EuclideanSpace ℂ X)‖ := by
  simpa [EuclideanSpace.inner_toLp_toLp, Matrix.col, Matrix.mul_apply,
    Matrix.conjTranspose_apply, dotProduct, mul_comm] using
    (norm_inner_le_norm (𝕜 := ℂ)
      (WithLp.toLp 2 (U.col i) : EuclideanSpace ℂ X)
      (WithLp.toLp 2 (A.col i) : EuclideanSpace ℂ X))

/-- An operator-norm contraction pairs with a matrix by at most its trace norm. -/
theorem norm_trace_conjTranspose_mul_le_matrixTraceNorm (U A : Matrix X Y ℂ)
    (hU : ‖U‖ ≤ 1) : ‖(Uᴴ * A).trace‖ ≤ matrixTraceNorm A := by
  let h := (Matrix.posSemidef_conjTranspose_mul_self A).1
  let V := h.eigenvectorUnitary
  change ‖(Uᴴ * A).trace‖ ≤ _
  rw [← trace_conjTranspose_mul_unitary_right U A V,
    matrixTraceNorm_eq_sum_sqrt_eigenvalues]
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hV : ‖(V : Matrix Y Y ℂ)‖ ≤ 1 :=
    l2_opNorm_le_one_of_conjTranspose_mul _ (Unitary.coe_star_mul_self V)
  have hUV : ‖U * (V : Matrix Y Y ℂ)‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul U (V : Matrix Y Y ℂ)).trans
      (by simpa using mul_le_mul hU hV (norm_nonneg (V : Matrix Y Y ℂ)) zero_le_one)
  have hcolW : ‖(WithLp.toLp 2 ((A * (V : Matrix Y Y ℂ)).col i) : EuclideanSpace ℂ X)‖ =
      Real.sqrt (h.eigenvalues i) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [col_norm_sq, gram_mul_eigenvectors A h, Matrix.diagonal_apply_eq, Complex.ofReal_re,
      Real.sq_sqrt ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i)]
  calc
    _ ≤ ‖(WithLp.toLp 2 ((U * (V : Matrix Y Y ℂ)).col i) : EuclideanSpace ℂ X)‖ *
        ‖(WithLp.toLp 2 ((A * (V : Matrix Y Y ℂ)).col i) : EuclideanSpace ℂ X)‖ :=
      norm_gram_pairing_diagonal_le _ _ _
    _ ≤ _ := by
      rw [hcolW]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        ((col_norm_le_opNorm _ _).trans hUV) (Real.sqrt_nonneg _)

/-- A partial isometry attains operator-norm duality for the trace norm. -/
theorem exists_matrixTraceNorm_attainer (A : Matrix X Y ℂ) :
    ∃ U : Matrix X Y ℂ, ‖U‖ ≤ 1 ∧ matrixTraceNorm A = ((Uᴴ * A).trace).re := by
  let h := (Matrix.posSemidef_conjTranspose_mul_self A).1
  let V := h.eigenvectorUnitary
  let W : Matrix X Y ℂ := A * (V : Matrix Y Y ℂ)
  let eigenvalues := h.eigenvalues
  let D : Matrix Y Y ℂ := Matrix.diagonal (fun i ↦ ((Real.sqrt (eigenvalues i))⁻¹ : ℝ))
  -- Multiply each nonzero column of W by the inverse of its norm.
  let C := W * D
  let U := C * (V : Matrix Y Y ℂ)ᴴ
  have hD : Dᴴ = D := by
    simp [D]
  have hW := gram_mul_eigenvectors A h
  have hV : (V : Matrix Y Y ℂ)ᴴ * V = 1 :=
    Unitary.coe_star_mul_self V
  have hUV : U * (V : Matrix Y Y ℂ) = C := by
    change (C * (V : Matrix Y Y ℂ)ᴴ) * (V : Matrix Y Y ℂ) = C
    rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hnonneg (i : Y) : 0 ≤ eigenvalues i :=
    (Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i
  have hsqrt (i : Y) : (Real.sqrt (eigenvalues i))⁻¹ * eigenvalues i = Real.sqrt (eigenvalues i) := by
    by_cases hi : eigenvalues i = 0
    · simp [hi]
    · have hne : Real.sqrt (eigenvalues i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2
        (lt_of_le_of_ne (hnonneg i) (Ne.symm hi)))
      calc
        _ = (Real.sqrt (eigenvalues i))⁻¹ * (Real.sqrt (eigenvalues i)) ^ 2 := by
          rw [Real.sq_sqrt (hnonneg i)]
        _ = _ := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hCW : Cᴴ * W = Matrix.diagonal (fun i ↦ (Real.sqrt (eigenvalues i) : ℂ)) := by
    change (W * D)ᴴ * W = _
    rw [Matrix.conjTranspose_mul, hD, Matrix.mul_assoc, hW]
    simp only [D, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact_mod_cast hsqrt i
  have hCC : Cᴴ * C = Matrix.diagonal
      (fun i ↦ ((Real.sqrt (eigenvalues i) * (Real.sqrt (eigenvalues i))⁻¹ : ℝ) : ℂ)) := by
    change Cᴴ * (W * D) = _
    rw [← Matrix.mul_assoc, hCW]
    simp only [D, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul, Complex.ofReal_inv]
  have hC : ‖C‖ ≤ 1 := by
    have hgram : ‖Cᴴ * C‖ ≤ 1 := by
      rw [hCC, Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      intro i
      by_cases hi : Real.sqrt (eigenvalues i) = 0
      · simp [hi]
      · simp [mul_inv_cancel₀ hi]
    rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hgram
    nlinarith [norm_nonneg C]
  refine ⟨U, ?_, ?_⟩
  · have hvnorm : ‖(V : Matrix Y Y ℂ)‖ ≤ 1 :=
      l2_opNorm_le_one_of_conjTranspose_mul _ hV
    exact (Matrix.l2_opNorm_mul _ _).trans
      (by simpa [Matrix.l2_opNorm_conjTranspose] using
        mul_le_mul hC hvnorm (norm_nonneg _) zero_le_one)
  · rw [matrixTraceNorm_eq_sum_sqrt_eigenvalues, ← trace_conjTranspose_mul_unitary_right U A V,
      hUV, ← show W = A * (V : Matrix Y Y ℂ) from rfl, hCW, Matrix.trace_diagonal, Complex.re_sum]
    simp [eigenvalues]

theorem matrixTraceNorm_add_le (A B : Matrix X Y ℂ) :
    matrixTraceNorm (A + B) ≤ matrixTraceNorm A + matrixTraceNorm B := by
  obtain ⟨U, hU, htrace⟩ := exists_matrixTraceNorm_attainer (A + B)
  rw [htrace, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add
    ((Complex.re_le_norm _).trans (norm_trace_conjTranspose_mul_le_matrixTraceNorm U A hU))
    ((Complex.re_le_norm _).trans (norm_trace_conjTranspose_mul_le_matrixTraceNorm U B hU))

theorem matrixTraceNorm_smul_le (c : ℂ) (A : Matrix X Y ℂ) :
    matrixTraceNorm (c • A) ≤ ‖c‖ * matrixTraceNorm A := by
  obtain ⟨U, hU, htrace⟩ := exists_matrixTraceNorm_attainer (c • A)
  rw [htrace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  calc
    _ ≤ ‖c * (Uᴴ * A).trace‖ := Complex.re_le_norm _
    _ ≤ _ := by
      rw [norm_mul]
      gcongr
      exact norm_trace_conjTranspose_mul_le_matrixTraceNorm U A hU

@[simp] theorem matrixTraceNorm_zero : matrixTraceNorm (0 : Matrix X Y ℂ) = 0 := by
  obtain ⟨U, _, htrace⟩ := exists_matrixTraceNorm_attainer (0 : Matrix X Y ℂ)
  simpa using htrace

theorem matrixTraceNorm_smul (c : ℂ) (A : Matrix X Y ℂ) :
    matrixTraceNorm (c • A) = ‖c‖ * matrixTraceNorm A := by
  apply le_antisymm (matrixTraceNorm_smul_le c A)
  by_cases hc : c = 0
  · simp [hc]
  · have h := matrixTraceNorm_smul_le c⁻¹ (c • A)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h
    rwa [← div_eq_inv_mul, le_div_iff₀ (norm_pos_iff.mpr hc), mul_comm] at h

theorem matrixTraceNorm_kronecker {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    matrixTraceNorm (A ⊗ₖ B) = matrixTraceNorm A * matrixTraceNorm B := by
  have hA := (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have hB := (Matrix.posSemidef_conjTranspose_mul_self B).nonneg
  have hPA := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  have hPB := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Bᴴ * B))
  have hroot : CFC.sqrt ((Aᴴ * A) ⊗ₖ (Bᴴ * B)) =
      CFC.sqrt (Aᴴ * A) ⊗ₖ CFC.sqrt (Bᴴ * B) := by
    apply (CFC.sqrt_eq_iff _ _ ((Matrix.posSemidef_conjTranspose_mul_self A).kronecker
      (Matrix.posSemidef_conjTranspose_mul_self B)).nonneg (hPA.kronecker hPB).nonneg).2
    simp only [← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self _ hA,
      CFC.sqrt_mul_sqrt_self _ hB]
  have him : (CFC.sqrt (Aᴴ * A)).trace.im = 0 := by
    have he := congrArg Matrix.trace hPA.isHermitian.eq
    have hi := congrArg Complex.im he
    simp at hi
    linarith
  simp only [matrixTraceNorm, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    hroot, Matrix.trace_kronecker, Complex.mul_re, him, zero_mul, sub_zero]

/-- Right-associated finite Kronecker products, with a one-dimensional tensor unit. -/
def TensorIdx (I : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => I × TensorIdx I n

instance tensorFintype {I : Type} [Fintype I] : (n : ℕ) → Fintype (TensorIdx I n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => @instFintypeProd I (TensorIdx I n) _ (tensorFintype n)

instance tensorDecidableEq {I : Type} [DecidableEq I] : (n : ℕ) → DecidableEq (TensorIdx I n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => @instDecidableEqProd I (TensorIdx I n) _ (tensorDecidableEq n)

def tensorMatrix {I : Type} : (n : ℕ) → (Fin n → Matrix I I ℂ) →
    Matrix (TensorIdx I n) (TensorIdx I n) ℂ
  | 0, _ => (1 : Matrix Unit Unit ℂ)
  | n + 1, v => v 0 ⊗ₖ tensorMatrix n (fun j => v j.succ)

theorem matrixTraceNorm_tensorMatrix {I : Type} [Fintype I] [DecidableEq I]
    (n : ℕ) (v : Fin n → Matrix I I ℂ) :
    matrixTraceNorm (tensorMatrix n v) = ∏ j, matrixTraceNorm (v j) := by
  induction n with
  | zero =>
    change matrixTraceNorm (1 : Matrix Unit Unit ℂ) = _
    simp [matrixTraceNorm]
  | succ n ih =>
    change matrixTraceNorm (v 0 ⊗ₖ tensorMatrix n _) = _
    rw [Fin.prod_univ_succ]
    exact (matrixTraceNorm_kronecker _ _).trans (congrArg (_ * ·) (ih _))

/-- Read one index of a tensor basis word. -/
def tensorWord {I : Type} : (n : ℕ) → TensorIdx I n → Fin n → I
  | 0, _, j => Fin.elim0 j
  | n + 1, w, j => Fin.cases w.1 (tensorWord n w.2) j

theorem tensorMatrix_entry {I : Type} (n : ℕ) (v : Fin n → Matrix I I ℂ)
    (s t : TensorIdx I n) :
    tensorMatrix n v s t = ∏ i, v i (tensorWord n s i) (tensorWord n t i) := by
  induction n with
  | zero => cases s; cases t; simp [tensorMatrix]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    change _ * tensorMatrix n _ _ _ = _ * _
    exact congrArg (_ * ·) (ih _ _ _)

def matrixEntry {I : Type} (s t : I) : Matrix I I ℂ →ₗ[ℝ] ℂ where
  toFun v := v s t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Tensoring all arguments is real multilinear. -/
noncomputable def tensorMultilinear {I : Type} (n : ℕ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => Matrix I I ℂ)
      (Matrix (TensorIdx I n) (TensorIdx I n) ℂ) := by
  let f (s t : TensorIdx I n) :=
    (MultilinearMap.mkPiAlgebra ℝ (Fin n) ℂ).compLinearMap
      (fun i => matrixEntry (tensorWord n s i) (tensorWord n t i))
  exact MultilinearMap.pi (fun s => MultilinearMap.pi (f s))

@[simp] theorem tensorMultilinear_apply {I : Type} (n : ℕ) (v : Fin n → Matrix I I ℂ) :
    tensorMultilinear n v = tensorMatrix n v := by
  ext s t
  exact (tensorMatrix_entry n v s t).symm

end CDS.Quantum.Coset
