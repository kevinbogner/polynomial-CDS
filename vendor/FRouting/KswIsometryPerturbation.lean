import FRouting.CyclicTraceBound
import FRouting.FiniteDiamondCorrectness
import FRouting.FiniteKrausCorrectnessTransport
import FRouting.FiniteKrausReindex
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Diamond distance of nearby isometries

Two Stinespring isometries at Euclidean operator-norm distance `delta`
induce channels at full, unhalved diamond error at most `2 * delta`.
-/

namespace FRouting

open Matrix
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.L2Operator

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

private theorem l2_opNorm_unitary_conjugation {N : Type*}
    [Fintype N] [DecidableEq N]
    (U : Matrix.unitaryGroup N ℂ) (B : Matrix N N ℂ) :
    ‖(U : Matrix N N ℂ) * B * star U‖ = ‖B‖ := by
  calc
    _ = ‖(U : Matrix N N ℂ) * B‖ :=
      CStarRing.norm_mul_coe_unitary _ (star U)
    _ = ‖B‖ := CStarRing.norm_coe_unitary_mul U B

/-- Tensoring a matrix with a finite identity does not increase its induced
Euclidean operator norm. -/
theorem l2_opNorm_kronecker_one_le {n m r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤ ‖A‖ := by
  let P : Matrix (Fin n) (Fin n) ℂ := Aᴴ * A
  have hP : P.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  let U := hP.1.eigenvectorUnitary
  let d : Fin n → ℂ := RCLike.ofReal ∘ hP.1.eigenvalues
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal d
  have hPspec : P = (U : Matrix (Fin n) (Fin n) ℂ) * D * star U := by
    simpa [U, D, d, Unitary.conjStarAlgAut_apply] using
      hP.1.spectral_theorem
  let UI : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ :=
    (U : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
      (1 : Matrix (Fin r) (Fin r) ℂ)
  have hUI_mem : UI ∈ Matrix.unitaryGroup (Fin n × Fin r) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simp only [UI, star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker]
    rw [← Matrix.mul_kronecker_mul]
    have hUmat : (U : Matrix (Fin n) (Fin n) ℂ) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using
        Unitary.mul_star_self_of_mem U.property
    rw [hUmat, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.one_kronecker_one]
  let Ug : Matrix.unitaryGroup (Fin n × Fin r) ℂ := ⟨UI, hUI_mem⟩
  have hstarUI : star UI =
      (star U : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
        (1 : Matrix (Fin r) (Fin r) ℂ) := by
    simp [UI, star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker]
  have hPkron : P ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ) =
      UI * (D ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) * star UI := by
    calc
      (P ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) =
          (((U : Matrix (Fin n) (Fin n) ℂ) * D *
            (star U : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ
              (1 : Matrix (Fin r) (Fin r) ℂ)) :=
        congrArg (fun X => X ⊗ₖ
          (1 : Matrix (Fin r) (Fin r) ℂ)) hPspec
      _ = (((U : Matrix (Fin n) (Fin n) ℂ) * D) ⊗ₖ
            (1 : Matrix (Fin r) (Fin r) ℂ)) *
            ((star U : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
              (1 : Matrix (Fin r) (Fin r) ℂ)) := by
        simpa only [Matrix.mul_assoc, Matrix.one_mul] using
          (Matrix.mul_kronecker_mul
            ((U : Matrix (Fin n) (Fin n) ℂ) * D)
            (star U : Matrix (Fin n) (Fin n) ℂ)
            (1 : Matrix (Fin r) (Fin r) ℂ)
            (1 : Matrix (Fin r) (Fin r) ℂ))
      _ = (((U : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
            (1 : Matrix (Fin r) (Fin r) ℂ)) *
          (D ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))) *
            ((star U : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
              (1 : Matrix (Fin r) (Fin r) ℂ)) := by
        congr 1
        simpa only [Matrix.one_mul] using
          (Matrix.mul_kronecker_mul
            (U : Matrix (Fin n) (Fin n) ℂ) D
            (1 : Matrix (Fin r) (Fin r) ℂ)
            (1 : Matrix (Fin r) (Fin r) ℂ))
      _ = UI * (D ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) * star UI := by
        rw [hstarUI]
  have hDkron : ‖D ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤ ‖D‖ := by
    rw [show (1 : Matrix (Fin r) (Fin r) ℂ) =
      Matrix.diagonal (fun _ => (1 : ℂ)) by
        ext i j
        simp [Matrix.one_apply, Matrix.diagonal_apply]]
    rw [Matrix.diagonal_kronecker_diagonal,
      Matrix.l2_opNorm_diagonal, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg d)).mpr
    intro p
    simpa only [norm_mul, norm_one, mul_one] using
      norm_le_pi_norm d p.1
  have hPnorm : ‖P‖ = ‖D‖ := by
    rw [hPspec]
    exact l2_opNorm_unitary_conjugation U D
  have hPkronNorm :
      ‖P ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤ ‖P‖ := by
    rw [hPkron]
    change ‖(Ug : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ) *
      (D ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) * star Ug‖ ≤ ‖P‖
    rw [l2_opNorm_unitary_conjugation, hPnorm]
    exact hDkron
  have hsquareLeft :
      ‖A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)‖ ^ 2 =
        ‖P ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)‖ := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self]
    congr 1
    simp only [Matrix.conjTranspose_kronecker]
    rw [← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
      Matrix.mul_one]
  have hsquareRight : ‖A‖ ^ 2 = ‖P‖ := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self]
  nlinarith [norm_nonneg A,
    norm_nonneg (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))]

/-- Trace distance between the outputs of two isometries is controlled by
twice their Euclidean operator-norm distance. -/
theorem densityTraceDistance_of_isometries_le {n m : ℕ}
    (V W : Matrix (Fin m) (Fin n) ℂ)
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1)
    (rho : DensityMatrix n) :
    densityTraceDistance
        ((FiniteKrausChannel.ofIsometry V hV).mapDensity rho)
        ((FiniteKrausChannel.ofIsometry W hW).mapDensity rho) ≤
      2 * ‖V - W‖ := by
  let A : Matrix (Fin m) (Fin m) ℂ :=
    V * rho.val * Vᴴ - W * rho.val * Wᴴ
  have hA : A.IsHermitian := by
    exact (rho.posSemidef.mul_mul_conjTranspose_same V).isHermitian.sub
      (rho.posSemidef.mul_mul_conjTranspose_same W).isHermitian
  let S : Matrix (Fin m) (Fin m) ℂ := hermitianSign A hA
  have hSnorm : ‖S‖ ≤ 1 := hermitianSign_l2_opNorm_le_one A hA
  let B : Matrix (Fin n) (Fin n) ℂ :=
    Vᴴ * S * (V - W) + (Vᴴ - Wᴴ) * S * W
  have hcycleV : (S * (V * rho.val * Vᴴ)).trace =
      (rho.val * (Vᴴ * S * V)).trace := by
    calc
      _ = ((S * V) * (rho.val * Vᴴ)).trace := by
        simp only [Matrix.mul_assoc]
      _ = ((rho.val * Vᴴ) * (S * V)).trace :=
        Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have hcycleW : (S * (W * rho.val * Wᴴ)).trace =
      (rho.val * (Wᴴ * S * W)).trace := by
    calc
      _ = ((S * W) * (rho.val * Wᴴ)).trace := by
        simp only [Matrix.mul_assoc]
      _ = ((rho.val * Wᴴ) * (S * W)).trace :=
        Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have hBexpand : B = Vᴴ * S * V - Wᴴ * S * W := by
    simp only [B, Matrix.mul_sub, Matrix.sub_mul]
    module
  have htrace : (S * A).trace = (rho.val * B).trace := by
    change (S * (V * rho.val * Vᴴ - W * rho.val * Wᴴ)).trace =
      (rho.val * B).trace
    rw [Matrix.mul_sub, Matrix.trace_sub, hcycleV, hcycleW,
      hBexpand, Matrix.mul_sub, Matrix.trace_sub]
  have hVnorm : ‖V‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul V hV
  have hWnorm : ‖W‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul W hW
  have hfirst : ‖Vᴴ * S * (V - W)‖ ≤ ‖V - W‖ := by
    calc
      ‖Vᴴ * S * (V - W)‖ ≤ ‖Vᴴ * S‖ * ‖V - W‖ :=
        Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Vᴴ‖ * ‖S‖) * ‖V - W‖ := by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * 1) * ‖V - W‖ := by
        gcongr
        simpa only [Matrix.l2_opNorm_conjTranspose] using hVnorm
      _ = ‖V - W‖ := by ring
  have hsecond : ‖(Vᴴ - Wᴴ) * S * W‖ ≤ ‖V - W‖ := by
    calc
      ‖(Vᴴ - Wᴴ) * S * W‖ ≤ ‖(Vᴴ - Wᴴ) * S‖ * ‖W‖ :=
        Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Vᴴ - Wᴴ‖ * ‖S‖) * ‖W‖ := by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
      _ ≤ (‖V - W‖ * 1) * 1 := by
        gcongr
        · rw [← Matrix.conjTranspose_sub,
            Matrix.l2_opNorm_conjTranspose]
      _ = ‖V - W‖ := by ring
  have hBnorm : ‖B‖ ≤ 2 * ‖V - W‖ := by
    calc
      ‖B‖ ≤ ‖Vᴴ * S * (V - W)‖ +
          ‖(Vᴴ - Wᴴ) * S * W‖ := norm_add_le _ _
      _ ≤ ‖V - W‖ + ‖V - W‖ := add_le_add hfirst hsecond
      _ = 2 * ‖V - W‖ := by ring
  unfold densityTraceDistance
  simp only [FiniteKrausChannel.mapDensity_val,
    FiniteKrausChannel.ofIsometry_action]
  change hermitianTraceNorm A hA ≤ 2 * ‖V - W‖
  rw [hermitianTraceNorm_eq_re_trace_sign_mul]
  change ((S * A).trace).re ≤ 2 * ‖V - W‖
  rw [htrace]
  exact (Complex.re_le_norm _).trans
    ((norm_trace_density_mul_le rho.posSemidef rho.trace_eq_one B).trans
      hBnorm)

namespace FiniteKrausChannel

/-- The matrix implementing an isometry on the system and the identity on a
finite reference, with both product carriers reindexed to standard `Fin`
bases. -/
def amplifiedIsometry {n m : ℕ}
    (V : Matrix (Fin m) (Fin n) ℂ) (referenceDim : ℕ) :
    Matrix (Fin (m * referenceDim)) (Fin (n * referenceDim)) ℂ :=
  equivalenceIsometry
      (finProdFinEquiv :
        Fin m × Fin referenceDim ≃ Fin (m * referenceDim)) *
    (V ⊗ₖ (1 : Matrix (Fin referenceDim) (Fin referenceDim) ℂ)) *
    equivalenceIsometry
      (finProdFinEquiv.symm :
        Fin (n * referenceDim) ≃ Fin n × Fin referenceDim)

/-- Canonically reindexed tensor extension of an isometry is again an
isometry. -/
theorem amplifiedIsometry_conjTranspose_mul {n m : ℕ}
    (V : Matrix (Fin m) (Fin n) ℂ) (hV : Vᴴ * V = 1)
    (referenceDim : ℕ) :
    (amplifiedIsometry V referenceDim)ᴴ *
        amplifiedIsometry V referenceDim = 1 := by
  let Eout := equivalenceIsometry
    (finProdFinEquiv :
      Fin m × Fin referenceDim ≃ Fin (m * referenceDim))
  let Ein := equivalenceIsometry
    (finProdFinEquiv.symm :
      Fin (n * referenceDim) ≃ Fin n × Fin referenceDim)
  let T := V ⊗ₖ (1 : Matrix (Fin referenceDim) (Fin referenceDim) ℂ)
  have hEout : Eoutᴴ * Eout = 1 :=
    equivalenceIsometry_conjTranspose_mul finProdFinEquiv
  have hEin : Einᴴ * Ein = 1 :=
    equivalenceIsometry_conjTranspose_mul finProdFinEquiv.symm
  have hT : Tᴴ * T = 1 := by
    simp only [T, Matrix.conjTranspose_kronecker]
    rw [← Matrix.mul_kronecker_mul, hV,
      Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.one_kronecker_one]
  change (Eout * T * Ein)ᴴ * (Eout * T * Ein) = 1
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Eoutᴴ Eout (T * Ein), hEout,
    Matrix.one_mul, ← Matrix.mul_assoc Tᴴ T Ein, hT,
    Matrix.one_mul, hEin]

/-- The amplified isometry action is exactly the repository's canonically
reindexed amplified channel action. -/
theorem amplifiedIsometry_action {n m : ℕ}
    (V : Matrix (Fin m) (Fin n) ℂ) (hV : Vᴴ * V = 1)
    (referenceDim : ℕ)
    (M : Matrix (Fin (n * referenceDim))
      (Fin (n * referenceDim)) ℂ) :
    (ofIsometry (amplifiedIsometry V referenceDim)
      (amplifiedIsometry_conjTranspose_mul V hV referenceDim)).action M =
      reindexProductMatrix
        (((ofIsometry V hV).tensor
          (identity : FiniteKrausChannel (Fin 1)
            (Fin referenceDim) (Fin referenceDim))).action
          (productMatrixOfReindexed M)) := by
  rw [ofIsometry_action]
  let Eout := equivalenceIsometry
    (finProdFinEquiv :
      Fin m × Fin referenceDim ≃ Fin (m * referenceDim))
  let Ein := equivalenceIsometry
    (finProdFinEquiv.symm :
      Fin (n * referenceDim) ≃ Fin n × Fin referenceDim)
  let T := V ⊗ₖ (1 : Matrix (Fin referenceDim) (Fin referenceDim) ℂ)
  change (Eout * T * Ein) * M * (Eout * T * Ein)ᴴ = _
  have hEinAction : Ein * M * Einᴴ = productMatrixOfReindexed M := by
    simpa [Ein, reindex, ofIsometry, productMatrixOfReindexed] using
      reindex_action
        (finProdFinEquiv.symm :
          Fin (n * referenceDim) ≃ Fin n × Fin referenceDim) M
  have hTensorAction :
      T * productMatrixOfReindexed M * Tᴴ =
        ((ofIsometry V hV).tensor
          (identity : FiniteKrausChannel (Fin 1)
          (Fin referenceDim) (Fin referenceDim))).action
          (productMatrixOfReindexed M) := by
    simp [action_apply, tensor_kraus, ofIsometry, identity, T]
  have hEoutAction (X : Matrix
      (Fin m × Fin referenceDim) (Fin m × Fin referenceDim) ℂ) :
      Eout * X * Eoutᴴ = reindexProductMatrix X := by
    simpa [Eout, reindex, ofIsometry, reindexProductMatrix] using
      reindex_action
        (finProdFinEquiv :
          Fin m × Fin referenceDim ≃ Fin (m * referenceDim)) X
  calc
    (Eout * T * Ein) * M * (Eout * T * Ein)ᴴ =
        Eout * (T * (Ein * M * Einᴴ) * Tᴴ) * Eoutᴴ := by
      simp only [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = Eout * (T * productMatrixOfReindexed M * Tᴴ) * Eoutᴴ := by
      rw [hEinAction]
    _ = Eout *
        (((ofIsometry V hV).tensor
          (identity : FiniteKrausChannel (Fin 1)
            (Fin referenceDim) (Fin referenceDim))).action
          (productMatrixOfReindexed M)) * Eoutᴴ := by
      rw [hTensorAction]
    _ = _ := hEoutAction _

/-- Sandwiching tensor extensions by contractions does not increase the
distance of the underlying system matrices. -/
theorem l2_opNorm_sandwiched_kronecker_sub_le
    {n m r inputDim outputDim : ℕ}
    (Eout : Matrix (Fin outputDim) (Fin m × Fin r) ℂ)
    (Ein : Matrix (Fin n × Fin r) (Fin inputDim) ℂ)
    (V W : Matrix (Fin m) (Fin n) ℂ)
    (hEoutNorm : ‖Eout‖ ≤ 1) (hEinNorm : ‖Ein‖ ≤ 1) :
    ‖Eout * (V ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) * Ein -
        Eout * (W ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) * Ein‖ ≤
      ‖V - W‖ := by
  have hsub :
      Eout * (V ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) * Ein -
        Eout * (W ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) * Ein =
      Eout * ((V - W) ⊗ₖ
        (1 : Matrix (Fin r) (Fin r) ℂ)) * Ein := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext p q
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply]
    ring
  rw [hsub]
  calc
    ‖Eout * ((V - W) ⊗ₖ
        (1 : Matrix (Fin r) (Fin r) ℂ)) * Ein‖ ≤
        ‖Eout * ((V - W) ⊗ₖ
          (1 : Matrix (Fin r) (Fin r) ℂ))‖ *
          ‖Ein‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Eout‖ * ‖(V - W) ⊗ₖ
          (1 : Matrix (Fin r) (Fin r) ℂ)‖) *
          ‖Ein‖ := by
      gcongr
      exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * ‖V - W‖) * 1 := by
      gcongr
      exact l2_opNorm_kronecker_one_le (V - W)
    _ = ‖V - W‖ := by ring

/-- Bundled density outputs of the amplified isometry agree with the direct
amplified-channel construction. -/
theorem amplifiedIsometry_mapDensity {n m : ℕ}
    (V : Matrix (Fin m) (Fin n) ℂ) (hV : Vᴴ * V = 1)
    (referenceDim : ℕ) (rho : DensityMatrix (n * referenceDim)) :
    (ofIsometry (amplifiedIsometry V referenceDim)
      (amplifiedIsometry_conjTranspose_mul V hV referenceDim)).mapDensity
        rho =
      (ofIsometry V hV).amplifiedMapDensity referenceDim rho := by
  apply DensityMatrix.ext_val
  rw [mapDensity_val, amplifiedIsometry_action,
    amplifiedMapDensity_val]

/-- The full, unhalved diamond error between channels induced by two
isometries is at most twice their Euclidean operator-norm distance. -/
theorem fullDiamondErrorAtMost_ofIsometries {n m : ℕ}
    (V W : Matrix (Fin m) (Fin n) ℂ)
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) :
    FullDiamondErrorAtMost (ofIsometry V hV) (ofIsometry W hW)
      (2 * ‖V - W‖) := by
  constructor
  · intro rho
    exact densityTraceDistance_of_isometries_le V W hV hW rho
  · intro referenceDim href rho
    let AV := amplifiedIsometry V referenceDim
    let AW := amplifiedIsometry W referenceDim
    have hAV : AVᴴ * AV = 1 :=
      amplifiedIsometry_conjTranspose_mul V hV referenceDim
    have hAW : AWᴴ * AW = 1 :=
      amplifiedIsometry_conjTranspose_mul W hW referenceDim
    have hdist := densityTraceDistance_of_isometries_le
      AV AW hAV hAW rho
    let Eout := equivalenceIsometry
      (finProdFinEquiv :
        Fin m × Fin referenceDim ≃ Fin (m * referenceDim))
    let Ein := equivalenceIsometry
      (finProdFinEquiv.symm :
        Fin (n * referenceDim) ≃ Fin n × Fin referenceDim)
    have hEoutIso : Eoutᴴ * Eout = 1 :=
      equivalenceIsometry_conjTranspose_mul finProdFinEquiv
    have hEinIso : Einᴴ * Ein = 1 :=
      equivalenceIsometry_conjTranspose_mul finProdFinEquiv.symm
    have hEoutNorm : ‖Eout‖ ≤ (1 : ℝ) :=
      l2_opNorm_le_one_of_conjTranspose_mul Eout hEoutIso
    have hEinNorm : ‖Ein‖ ≤ (1 : ℝ) :=
      l2_opNorm_le_one_of_conjTranspose_mul Ein hEinIso
    have hAmpNorm : ‖AV - AW‖ ≤ ‖V - W‖ := by
      dsimp only [AV, AW, amplifiedIsometry]
      exact l2_opNorm_sandwiched_kronecker_sub_le
        (n := n) (m := m) (r := referenceDim)
        (inputDim := n * referenceDim)
        (outputDim := m * referenceDim)
        Eout Ein V W hEoutNorm hEinNorm
    rw [amplifiedIsometry_mapDensity V hV,
      amplifiedIsometry_mapDensity W hW] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_left
      hAmpNorm (by norm_num))

end FiniteKrausChannel

end FRouting
