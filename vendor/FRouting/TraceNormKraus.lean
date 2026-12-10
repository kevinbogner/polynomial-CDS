import FRouting.FiniteKraus
import FRouting.PSDTrace

/-!
# Hermitian trace norm and finite Kraus channels

This file proves the elementary trace-norm facts needed for finite Kraus
channels directly from finite-dimensional spectral decompositions.
-/

namespace FRouting

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ}

private theorem trace_isHermitian_cfc
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) :
    (hA.cfc f).trace = ∑ i, (f (hA.eigenvalues i) : ℂ) := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal]
  rfl

private theorem posPart_eq_cfc
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    A⁺ = hA.cfc (fun x : ℝ ↦ x⁺) := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc (hf0 := by simp), hA.cfc_eq]

private theorem negPart_eq_cfc
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    A⁻ = hA.cfc (fun x : ℝ ↦ x⁻) := by
  rw [CFC.negPart_def, cfcₙ_eq_cfc (hf0 := by simp), hA.cfc_eq]

private theorem posPart_posSemidef (A : Matrix (Fin n) (Fin n) ℂ) :
    A⁺.PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg A)

private theorem negPart_posSemidef (A : Matrix (Fin n) (Fin n) ℂ) :
    A⁻.PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg A)

private theorem hermitianTraceNorm_eq_trace_parts
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    hermitianTraceNorm A hA = (A⁺.trace).re + (A⁻.trace).re := by
  rw [hermitianTraceNorm, posPart_eq_cfc hA, negPart_eq_cfc hA,
    trace_isHermitian_cfc, trace_isHermitian_cfc]
  rw [Complex.re_sum, Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact (posPart_add_negPart (hA.eigenvalues i)).symm

private noncomputable def spectralSign (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

private theorem spectralSign_mul (x : ℝ) :
    spectralSign x * x = |x| := by
  by_cases hx : 0 ≤ x
  · simp [spectralSign, hx, abs_of_nonneg hx]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    simp [spectralSign, hx, abs_of_nonpos hx']

private theorem spectralSign_le_one (x : ℝ) : spectralSign x ≤ 1 := by
  by_cases hx : 0 ≤ x <;> simp [spectralSign, hx]

private theorem neg_one_le_spectralSign (x : ℝ) : -1 ≤ spectralSign x := by
  by_cases hx : 0 ≤ x <;> simp [spectralSign, hx]

/-- Spectral sign of a Hermitian matrix, with the zero eigenspace assigned
the value one. -/
noncomputable def hermitianSign
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    Matrix (Fin n) (Fin n) ℂ :=
  hA.cfc spectralSign

private theorem cfc_posSemidef
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) :
    (hA.cfc f).PosSemidef := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact Complex.nonneg_iff.mpr ⟨hf i, by simp⟩

private theorem cfc_one_sub
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    hA.cfc (fun x ↦ 1 - f x) = 1 - hA.cfc f := by
  unfold Matrix.IsHermitian.cfc
  rw [← map_one (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ)
    hA.eigenvectorUnitary), ← map_sub]
  apply congrArg (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ)
    hA.eigenvectorUnitary)
  ext i j
  by_cases hij : i = j <;>
    simp [Function.comp_def, hij]

private theorem cfc_one_add
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    hA.cfc (fun x ↦ 1 + f x) = 1 + hA.cfc f := by
  unfold Matrix.IsHermitian.cfc
  rw [← map_one (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ)
    hA.eigenvectorUnitary), ← map_add]
  apply congrArg (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ)
    hA.eigenvectorUnitary)
  ext i j
  by_cases hij : i = j <;>
    simp [Function.comp_def, hij]

private theorem one_sub_hermitianSign_posSemidef
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) - hermitianSign A hA).PosSemidef := by
  rw [hermitianSign]
  rw [← cfc_one_sub hA spectralSign]
  exact cfc_posSemidef hA _ (fun i ↦ sub_nonneg.mpr
    (spectralSign_le_one (hA.eigenvalues i)))

private theorem one_add_hermitianSign_posSemidef
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) + hermitianSign A hA).PosSemidef := by
  rw [hermitianSign]
  rw [← cfc_one_add hA spectralSign]
  apply cfc_posSemidef hA
  intro i
  linarith [neg_one_le_spectralSign (hA.eigenvalues i)]

/-- The Hermitian trace norm is attained by pairing with its spectral sign. -/
theorem hermitianTraceNorm_eq_re_trace_sign_mul
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    hermitianTraceNorm A hA =
      ((hermitianSign A hA * A).trace).re := by
  rw [hermitianTraceNorm, hermitianSign, Matrix.IsHermitian.cfc]
  have hmul :
      ((Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ))
          hA.eigenvectorUnitary
          (Matrix.diagonal
            (RCLike.ofReal ∘ spectralSign ∘ hA.eigenvalues))) * A =
        ((Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ))
          hA.eigenvectorUnitary
          (Matrix.diagonal
            (RCLike.ofReal ∘ spectralSign ∘ hA.eigenvalues))) *
        ((Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ))
          hA.eigenvectorUnitary
          (Matrix.diagonal
            (RCLike.ofReal ∘ hA.eigenvalues))) :=
    congrArg (fun X ↦
      ((Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ))
        hA.eigenvectorUnitary
        (Matrix.diagonal
          (RCLike.ofReal ∘ spectralSign ∘ hA.eigenvalues))) * X)
      hA.spectral_theorem
  rw [hmul, ← map_mul]
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simpa [Function.comp_def] using
    (spectralSign_mul (hA.eigenvalues i)).symm

/-- The spectral sign is Hermitian. -/
theorem hermitianSign_isHermitian
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    (hermitianSign A hA).IsHermitian := by
  have hsub := (one_sub_hermitianSign_posSemidef A hA).isHermitian
  have hone : (1 : Matrix (Fin n) (Fin n) ℂ).IsHermitian :=
    Matrix.isHermitian_one
  have h := hone.sub hsub
  simpa only [sub_sub_cancel] using h

/-- The spectral sign is a contraction in the induced Euclidean operator
norm. -/
theorem hermitianSign_l2_opNorm_le_one
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    ‖hermitianSign A hA‖ ≤ 1 := by
  rw [hermitianSign, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  let U := hA.eigenvectorUnitary
  let D : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (RCLike.ofReal ∘ spectralSign ∘ hA.eigenvalues)
  change ‖(U : Matrix (Fin n) (Fin n) ℂ) * D * star U‖ ≤ 1
  calc
    ‖(U : Matrix (Fin n) (Fin n) ℂ) * D * star U‖ = ‖D‖ := by
      calc
        _ = ‖(U : Matrix (Fin n) (Fin n) ℂ) * D‖ :=
          CStarRing.norm_mul_coe_unitary _ (star U)
        _ = _ := CStarRing.norm_coe_unitary_mul U _
    _ = ‖RCLike.ofReal ∘ spectralSign ∘ hA.eigenvalues‖ :=
      Matrix.l2_opNorm_diagonal _
    _ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      by_cases hi : 0 ≤ hA.eigenvalues i <;>
        simp [spectralSign, hi]

private theorem hermitianTraceNorm_le_trace_decomposition
    (A P Q : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hdecomp : A = P - Q) :
    hermitianTraceNorm A hA ≤ (P.trace).re + (Q.trace).re := by
  let S := hermitianSign A hA
  have hminus : ((1 : Matrix (Fin n) (Fin n) ℂ) - S).PosSemidef := by
    exact one_sub_hermitianSign_posSemidef A hA
  have hplus : ((1 : Matrix (Fin n) (Fin n) ℂ) + S).PosSemidef := by
    exact one_add_hermitianSign_posSemidef A hA
  have hp0 := (trace_mul_posSemidef hP hminus).1
  have hpExpand :
      (P * ((1 : Matrix (Fin n) (Fin n) ℂ) - S)).trace =
        P.trace - (S * P).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
      Matrix.trace_mul_comm P S]
  have hp : ((S * P).trace).re ≤ (P.trace).re := by
    rw [hpExpand, Complex.sub_re, sub_nonneg] at hp0
    exact hp0
  have hq0 := (trace_mul_posSemidef hQ hplus).1
  have hqExpand :
      (Q * ((1 : Matrix (Fin n) (Fin n) ℂ) + S)).trace =
        Q.trace + (S * Q).trace := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add,
      Matrix.trace_mul_comm Q S]
  have hq : -(Q.trace).re ≤ ((S * Q).trace).re := by
    rw [hqExpand, Complex.add_re] at hq0
    linarith
  rw [hermitianTraceNorm_eq_re_trace_sign_mul]
  change ((S * A).trace).re ≤ _
  have htrace :
      ((S * A).trace).re =
        ((S * P).trace).re - ((S * Q).trace).re := by
    rw [hdecomp, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  rw [htrace]
  linarith

/-- Triangle inequality for the spectral trace norm on Hermitian matrices. -/
theorem hermitianTraceNorm_add_le
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hermitianTraceNorm (A + B) (hA.add hB) ≤
      hermitianTraceNorm A hA + hermitianTraceNorm B hB := by
  have hdecomp : A + B = (A⁺ + B⁺) - (A⁻ + B⁻) := by
    have hAparts := CFC.posPart_sub_negPart A hA.isSelfAdjoint
    have hBparts := CFC.posPart_sub_negPart B hB.isSelfAdjoint
    calc
      A + B = (A⁺ - A⁻) + (B⁺ - B⁻) := by rw [hAparts, hBparts]
      _ = (A⁺ + B⁺) - (A⁻ + B⁻) := by abel
  calc
    hermitianTraceNorm (A + B) (hA.add hB) ≤
        ((A⁺ + B⁺).trace).re + ((A⁻ + B⁻).trace).re :=
      hermitianTraceNorm_le_trace_decomposition
        (A + B) (A⁺ + B⁺) (A⁻ + B⁻) (hA.add hB)
        ((posPart_posSemidef A).add (posPart_posSemidef B))
        ((negPart_posSemidef A).add (negPart_posSemidef B)) hdecomp
    _ = ((A⁺).trace).re + ((A⁻).trace).re +
        (((B⁺).trace).re + ((B⁻).trace).re) := by
      simp only [Matrix.trace_add, Complex.add_re]
      ring
    _ = hermitianTraceNorm A hA + hermitianTraceNorm B hB := by
      rw [hermitianTraceNorm_eq_trace_parts,
        hermitianTraceNorm_eq_trace_parts]

/-- The spectral trace norm is invariant under negation. -/
theorem hermitianTraceNorm_neg
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    hermitianTraceNorm (-A) hA.neg = hermitianTraceNorm A hA := by
  rw [hermitianTraceNorm_eq_trace_parts,
    hermitianTraceNorm_eq_trace_parts, CFC.posPart_neg,
    CFC.negPart_neg, add_comm]

/-- Full trace distance is symmetric. -/
theorem densityTraceDistance_comm (rho sigma : DensityMatrix n) :
    densityTraceDistance rho sigma = densityTraceDistance sigma rho := by
  unfold densityTraceDistance
  have hneg : sigma.val - rho.val = -(rho.val - sigma.val) := by
    abel
  have hnorm := (hermitianTraceNorm_neg
    (rho.val - sigma.val) (density_sub_isHermitian rho sigma)).symm
  simpa only [hneg] using hnorm

namespace FiniteKrausChannel

universe uK

variable {K : Type uK} [Fintype K]

/-- Full trace distance is contractive under every finite Kraus channel. -/
theorem densityTraceDistance_mapDensity_le
    {n m : ℕ} (Phi : FiniteKrausChannel K (Fin n) (Fin m))
    (rho sigma : DensityMatrix n) :
    densityTraceDistance (Phi.mapDensity rho) (Phi.mapDensity sigma) ≤
      densityTraceDistance rho sigma := by
  let A : Matrix (Fin n) (Fin n) ℂ := rho.val - sigma.val
  have hA : A.IsHermitian := density_sub_isHermitian rho sigma
  have hparts : A⁺ - A⁻ = A :=
    CFC.posPart_sub_negPart A hA.isSelfAdjoint
  have hdecomp :
      (Phi.mapDensity rho).val - (Phi.mapDensity sigma).val =
        Phi.action A⁺ - Phi.action A⁻ := by
    rw [mapDensity_val, mapDensity_val]
    calc
      Phi.action rho.val - Phi.action sigma.val = Phi.action A := by
        rw [← map_sub]
      _ = Phi.action (A⁺ - A⁻) := congrArg Phi.action hparts.symm
      _ = Phi.action A⁺ - Phi.action A⁻ := map_sub Phi.action _ _
  unfold densityTraceDistance
  calc
    hermitianTraceNorm
        ((Phi.mapDensity rho).val - (Phi.mapDensity sigma).val)
        (density_sub_isHermitian (Phi.mapDensity rho) (Phi.mapDensity sigma)) ≤
        ((Phi.action A⁺).trace).re + ((Phi.action A⁻).trace).re :=
      hermitianTraceNorm_le_trace_decomposition
        ((Phi.mapDensity rho).val - (Phi.mapDensity sigma).val)
        (Phi.action A⁺) (Phi.action A⁻)
        (density_sub_isHermitian (Phi.mapDensity rho) (Phi.mapDensity sigma))
        (Phi.action_posSemidef (posPart_posSemidef A))
        (Phi.action_posSemidef (negPart_posSemidef A)) hdecomp
    _ = ((A⁺).trace).re + ((A⁻).trace).re := by
      rw [Phi.trace_action, Phi.trace_action]
    _ = hermitianTraceNorm A hA :=
      (hermitianTraceNorm_eq_trace_parts A hA).symm
    _ = hermitianTraceNorm (rho.val - sigma.val)
        (density_sub_isHermitian rho sigma) := rfl

end FiniteKrausChannel

/-- Orthogonal density matrices have the maximal full trace distance `2`. -/
theorem densityTraceDistance_eq_two_of_mul_eq_zero
    (rho sigma : DensityMatrix n) (horth : rho.val * sigma.val = 0) :
    densityTraceDistance rho sigma = 2 := by
  have hparts := CFC.posPart_negPart_unique
    (a := rho.val - sigma.val) (b := rho.val) (c := sigma.val)
    (by rfl) horth rho.posSemidef.nonneg sigma.posSemidef.nonneg
  unfold densityTraceDistance
  rw [hermitianTraceNorm_eq_trace_parts,
    hparts.1, hparts.2, rho.trace_eq_one, sigma.trace_eq_one]
  norm_num

/-- Pure density matrix of a computational-basis vector. -/
def computationalBasisDensity {d : ℕ} (i : Fin d) : DensityMatrix d where
  val := Matrix.diagonal (fun j ↦ if j = i then (1 : ℂ) else 0)
  posSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro j
    by_cases hji : j = i <;> simp [hji]
  trace_eq_one := by simp

/-- The computational-basis qubit state `|0⟩⟨0|`. -/
def qubitZeroDensity : DensityMatrix 2 :=
  computationalBasisDensity (0 : Fin 2)

/-- The computational-basis qubit state `|1⟩⟨1|`. -/
def qubitOneDensity : DensityMatrix 2 :=
  computationalBasisDensity (1 : Fin 2)

private theorem qubitBasisDensity_mul_eq_zero :
    qubitZeroDensity.val * qubitOneDensity.val = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitZeroDensity, qubitOneDensity, computationalBasisDensity,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- The two orthogonal computational-basis qubit states have full trace
distance `2`. -/
theorem qubitBasis_densityTraceDistance :
    densityTraceDistance qubitZeroDensity qubitOneDensity = 2 :=
  densityTraceDistance_eq_two_of_mul_eq_zero _ _
    qubitBasisDensity_mul_eq_zero

end FRouting
