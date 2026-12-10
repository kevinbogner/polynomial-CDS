import FRouting.ExternalHypotheses
import FRouting.FiniteKrausCorrectnessTransport
import FRouting.FiniteKrausDilation
import FRouting.KswTraceDistance
import FRouting.CyclicTraceInterpolation
import FRouting.KswIsometryPerturbation
import FRouting.KswEuclideanAlignment
import FRouting.KswOverlapOperatorNorm
import FRouting.KswConstantComplement
import FRouting.KswGeneralIsometryPerturbation
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Sion

/-!
# Finite-dimensional KSW information disturbance

This file proves the finite-dimensional information-disturbance statement
used by `KswSchrodingerDiamondHypothesis`.  The proof is specialized to an
identity target channel.  Its Stinespring environment is therefore
one-dimensional, so the common-environment step can be formulated directly
with an environment vector rather than a general partial isometry.
-/

namespace FRouting

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace KswInformationDisturbance

universe uE

variable {E : Type uE} [Fintype E] [DecidableEq E]

/-- The identity dilation with fixed environment vector `eta`. -/
def identityEnvironmentIsometry (eta : E → ℂ) :
    Matrix (Fin 2 × E) (Fin 2) ℂ :=
  fun qe q ↦ if qe.1 = q then eta qe.2 else 0

@[simp]
theorem identityEnvironmentIsometry_apply
    (eta : E → ℂ) (q q' : Fin 2) (e : E) :
    identityEnvironmentIsometry eta (q, e) q' =
      if q = q' then eta e else 0 := rfl

/-- A unit environment vector makes the identity dilation an isometry. -/
theorem identityEnvironmentIsometry_conjTranspose_mul
    (eta : E → ℂ)
    (heta : ∑ e, star (eta e) * eta e = 1) :
    (identityEnvironmentIsometry eta)ᴴ *
        identityEnvironmentIsometry eta = 1 := by
  ext q q'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    identityEnvironmentIsometry, Matrix.one_apply]
  by_cases hqq' : q = q'
  · subst q'
    rw [Fintype.sum_prod_type]
    simpa using heta
  · rw [Fintype.sum_prod_type]
    simp [hqq', Ne.symm hqq']

/-- The one-Kraus identity dilation channel associated to a unit
environment vector. -/
noncomputable def identityDilationChannel
    (eta : E → ℂ) (heta : ∑ e, star (eta e) * eta e = 1) :
    FiniteKrausChannel (Fin 1) (Fin 2) (Fin 2 × E) :=
  FiniteKrausChannel.ofIsometry (identityEnvironmentIsometry eta)
    (identityEnvironmentIsometry_conjTranspose_mul eta heta)

/-- Discarding the fixed environment from the identity dilation recovers the
input matrix exactly. -/
theorem discardEnvironment_identityDilationChannel_action
    (eta : E → ℂ) (heta : ∑ e, star (eta e) * eta e = 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ((FiniteKrausChannel.discardSecond (Fin 2) E).comp
        (identityDilationChannel eta heta)).action X = X := by
  rw [FiniteKrausChannel.comp_action,
    FiniteKrausChannel.discardSecond_action]
  simp only [identityDilationChannel,
    FiniteKrausChannel.ofIsometry_action]
  ext q q'
  simp only [environmentPartialTrace_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, identityEnvironmentIsometry]
  simp only [Finset.mul_sum, Finset.sum_mul]
  have hsum (c : ℂ) :
      ∑ e, eta e * (c * star (eta e)) = c := by
    calc
      (∑ e, eta e * (c * star (eta e))) =
          c * ∑ e, star (eta e) * eta e := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _he
        ring
      _ = c := by rw [heta, mul_one]
  fin_cases q'
  · simpa [mul_assoc] using hsum (X q 0)
  · simpa [mul_assoc] using hsum (X q 1)

/-- Rank-one environment matrix associated with a vector. -/
def environmentPureMatrix (eta : E → ℂ) : Matrix E E ℂ :=
  fun e e' ↦ eta e * star (eta e')

/-- Discarding the qubit from the identity dilation produces the fixed
rank-one environment matrix, scaled by the input trace. -/
theorem discardQubit_identityDilationChannel_action
    (eta : E → ℂ) (heta : ∑ e, star (eta e) * eta e = 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ((FiniteKrausChannel.discardFirst (Fin 2) E).comp
        (identityDilationChannel eta heta)).action X =
      X.trace • environmentPureMatrix eta := by
  rw [FiniteKrausChannel.comp_action,
    FiniteKrausChannel.discardFirst_action]
  simp only [identityDilationChannel,
    FiniteKrausChannel.ofIsometry_action]
  ext e e'
  simp only [firstFactorPartialTrace_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, identityEnvironmentIsometry,
    environmentPureMatrix, Matrix.smul_apply, smul_eq_mul]
  simp [Matrix.trace, Finset.mul_sum, Finset.sum_mul,
    mul_assoc, mul_left_comm, mul_comm]
  ring

universe uA uB uK

section RecoveredDilation

variable {A : Type uA} {B : Type uB} {K : Type uK}
variable [Fintype A] [DecidableEq A]
variable [Fintype B] [DecidableEq B]
variable [Fintype K] [DecidableEq K]

/-- Apply a recovery dilation to the `A` factor while retaining the original
`B` factor as part of the environment. -/
def recoveryLift {a : ℕ} (eA : A ≃ Fin a)
    (D : FiniteKrausChannel K (Fin a) (Fin 2)) :
    Matrix (Fin 2 × (B × K)) (B × A) ℂ :=
  fun qbk ba ↦
    if qbk.2.1 = ba.1 then D.kraus qbk.2.2 qbk.1 (eA ba.2) else 0

@[simp]
theorem recoveryLift_apply {a : ℕ} (eA : A ≃ Fin a)
    (D : FiniteKrausChannel K (Fin a) (Fin 2))
    (q : Fin 2) (b b' : B) (k : K) (aIndex : A) :
    recoveryLift (B := B) eA D (q, (b, k)) (b', aIndex) =
      if b = b' then D.kraus k q (eA aIndex) else 0 := rfl

/-- The lifted recovery is an isometry because the recovery Kraus family is
trace preserving. -/
theorem recoveryLift_conjTranspose_mul {a : ℕ} (eA : A ≃ Fin a)
    (D : FiniteKrausChannel K (Fin a) (Fin 2)) :
    (recoveryLift (B := B) eA D)ᴴ * recoveryLift (B := B) eA D = 1 := by
  ext ba ba'
  rcases ba with ⟨b, i⟩
  rcases ba' with ⟨b', i'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, recoveryLift,
    Matrix.one_apply, Prod.mk.injEq]
  simp_rw [Fintype.sum_prod_type]
  by_cases hbb' : b = b'
  · subst b'
    have hcomplete := congrFun (congrFun D.completeness (eA i)) (eA i')
    simp only [Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply] at hcomplete
    rw [Finset.sum_comm] at hcomplete
    by_cases hii' : i = i'
    · subst i'
      simpa using hcomplete
    · have he : eA i ≠ eA i' := fun h ↦ hii' (eA.injective h)
      simpa [hii', he] using hcomplete
  · simp [hbb', Ne.symm hbb']

/-- Tracing out `B × K` after the lifted recovery is the recovery channel
applied to the `A` marginal, including the supplied basis reindexing. -/
theorem discardEnvironment_recoveryLift_action {a : ℕ}
    (eA : A ≃ Fin a)
    (D : FiniteKrausChannel K (Fin a) (Fin 2))
    (Y : Matrix (B × A) (B × A) ℂ) :
    environmentPartialTrace (Fin 2) (B × K)
        (recoveryLift (B := B) eA D * Y *
          (recoveryLift (B := B) eA D)ᴴ) =
      D.action ((FiniteKrausChannel.reindex eA).action
        ((FiniteKrausChannel.discardFirst B A).action Y)) := by
  rw [FiniteKrausChannel.reindex_action,
    FiniteKrausChannel.discardFirst_action]
  ext q q'
  simp only [environmentPartialTrace_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, recoveryLift,
    FiniteKrausChannel.action_apply, Matrix.sum_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply,
    firstFactorPartialTrace_apply]
  simp_rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Finset.sum_mul]
  have hstar (P : Prop) [Decidable P] (z : ℂ) :
      star (if P then z else 0) = if P then star z else 0 := by
    by_cases hP : P <;> simp [hP]
  simp_rw [hstar]
  simp
  change
    (∑ b : B, ∑ k : K, ∑ i' : A, ∑ i : A,
      D.kraus k q (eA i) * Y (b, i) (b, i') *
        star (D.kraus k q' (eA i'))) =
    ∑ k : K, ∑ j' : Fin a, ∑ j : Fin a, ∑ b : B,
      D.kraus k q j * Y (b, eA.symm j) (b, eA.symm j') *
        star (D.kraus k q' j')
  calc
    (∑ b : B, ∑ k : K, ∑ i' : A, ∑ i : A,
        D.kraus k q (eA i) * Y (b, i) (b, i') *
          star (D.kraus k q' (eA i'))) =
        ∑ k : K, ∑ b : B, ∑ i' : A, ∑ i : A,
          D.kraus k q (eA i) * Y (b, i) (b, i') *
            star (D.kraus k q' (eA i')) := Finset.sum_comm
    _ = ∑ k : K, ∑ i' : A, ∑ b : B, ∑ i : A,
          D.kraus k q (eA i) * Y (b, i) (b, i') *
            star (D.kraus k q' (eA i')) := by
      apply Finset.sum_congr rfl
      intro k _hk
      exact Finset.sum_comm
    _ = ∑ k : K, ∑ i' : A, ∑ i : A, ∑ b : B,
          D.kraus k q (eA i) * Y (b, i) (b, i') *
            star (D.kraus k q' (eA i')) := by
      apply Finset.sum_congr rfl
      intro k _hk
      apply Finset.sum_congr rfl
      intro i' _hi'
      exact Finset.sum_comm
    _ = ∑ k : K, ∑ j' : Fin a, ∑ j : Fin a, ∑ b : B,
          D.kraus k q j * Y (b, eA.symm j) (b, eA.symm j') *
            star (D.kraus k q' j') := by
      apply Finset.sum_congr rfl
      intro k _hk
      calc
        (∑ i' : A, ∑ i : A, ∑ b : B,
            D.kraus k q (eA i) * Y (b, i) (b, i') *
              star (D.kraus k q' (eA i'))) =
            ∑ i' : A, ∑ j : Fin a, ∑ b : B,
              D.kraus k q j * Y (b, eA.symm j) (b, i') *
                star (D.kraus k q' (eA i')) := by
          apply Finset.sum_congr rfl
          intro i' _hi'
          simpa using eA.sum_comp (fun j : Fin a ↦
            ∑ b : B, D.kraus k q j *
              Y (b, eA.symm j) (b, i') *
                star (D.kraus k q' (eA i')))
        _ = ∑ j' : Fin a, ∑ j : Fin a, ∑ b : B,
              D.kraus k q j * Y (b, eA.symm j) (b, eA.symm j') *
                star (D.kraus k q' j') := by
          simpa using eA.sum_comp (fun j' : Fin a ↦
            ∑ j : Fin a, ∑ b : B,
              D.kraus k q j * Y (b, eA.symm j) (b, eA.symm j') *
                star (D.kraus k q' j'))

/-- If both recovery output and Kraus environment are discarded, the lifted
recovery leaves exactly the original `B` marginal. -/
theorem discardRecovery_recoveryLift_action {a : ℕ}
    (eA : A ≃ Fin a)
    (D : FiniteKrausChannel K (Fin a) (Fin 2))
    (Y : Matrix (B × A) (B × A) ℂ) :
    environmentPartialTrace B K
        (firstFactorPartialTrace (Fin 2) (B × K)
          (recoveryLift (B := B) eA D * Y *
            (recoveryLift (B := B) eA D)ᴴ)) =
      environmentPartialTrace B A Y := by
  ext b b'
  simp only [environmentPartialTrace_apply, firstFactorPartialTrace_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, recoveryLift]
  simp_rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Finset.sum_mul]
  have hstar (P : Prop) [Decidable P] (z : ℂ) :
      star (if P then z else 0) = if P then star z else 0 := by
    by_cases hP : P <;> simp [hP]
  simp_rw [hstar]
  simp
  have hcomplete (i i' : A) :
      (∑ k : K, ∑ q : Fin 2,
        star (D.kraus k q (eA i')) * D.kraus k q (eA i)) =
        if i = i' then 1 else 0 := by
    have h := congrFun (congrFun D.completeness (eA i')) (eA i)
    simp only [Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply] at h
    by_cases hii' : i = i'
    · subst i'
      simpa using h
    · have he : eA i' ≠ eA i := fun heq ↦ hii' (eA.injective heq.symm)
      simpa [hii', he] using h
  have hinner (i i' : A) :
      (∑ k : K, ∑ q : Fin 2,
        D.kraus k q (eA i) * Y (b, i) (b', i') *
          star (D.kraus k q (eA i'))) =
        Y (b, i) (b', i') * (if i = i' then 1 else 0) := by
    calc
      (∑ k : K, ∑ q : Fin 2,
          D.kraus k q (eA i) * Y (b, i) (b', i') *
            star (D.kraus k q (eA i'))) =
          Y (b, i) (b', i') *
            ∑ k : K, ∑ q : Fin 2,
              star (D.kraus k q (eA i')) * D.kraus k q (eA i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _hk
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _hq
        ring
      _ = Y (b, i) (b', i') * (if i = i' then 1 else 0) := by
        rw [hcomplete]
  calc
    _ = ∑ k : K, ∑ q : Fin 2, ∑ i' : A, ∑ i : A,
          D.kraus k q (eA i) * Y (b, i) (b', i') *
            star (D.kraus k q (eA i')) := by
      apply Finset.sum_congr rfl
      intro k _hk
      rw [Fin.sum_univ_two]
      rfl
    _ = ∑ k : K, ∑ i' : A, ∑ q : Fin 2, ∑ i : A,
          D.kraus k q (eA i) * Y (b, i) (b', i') *
            star (D.kraus k q (eA i')) := by
      apply Finset.sum_congr rfl
      intro k _hk
      exact Finset.sum_comm
    _ = ∑ k : K, ∑ i' : A, ∑ i : A, ∑ q : Fin 2,
          D.kraus k q (eA i) * Y (b, i) (b', i') *
            star (D.kraus k q (eA i')) := by
      apply Finset.sum_congr rfl
      intro k _hk
      apply Finset.sum_congr rfl
      intro i' _hi'
      exact Finset.sum_comm
    _ = ∑ i' : A, ∑ k : K, ∑ i : A, ∑ q : Fin 2,
          D.kraus k q (eA i) * Y (b, i) (b', i') *
            star (D.kraus k q (eA i')) := Finset.sum_comm
    _ = ∑ i' : A, ∑ i : A, ∑ k : K, ∑ q : Fin 2,
          D.kraus k q (eA i) * Y (b, i) (b', i') *
            star (D.kraus k q (eA i')) := by
      apply Finset.sum_congr rfl
      intro i' _hi'
      exact Finset.sum_comm
    _ = ∑ i' : A, ∑ i : A,
          Y (b, i) (b', i') * (if i = i' then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i' _hi'
      apply Finset.sum_congr rfl
      intro i _hi
      exact hinner i i'
    _ = ∑ i : A, Y (b, i) (b', i) := by
      simp [Finset.sum_ite_eq']

/-- The Stinespring isometry of the recovered Alice channel, with
environment ordered as `B × K`. -/
def recoveredIsometry {a : ℕ} (eA : A ≃ Fin a)
    (V : Matrix (B × A) (Fin 2) ℂ)
    (D : FiniteKrausChannel K (Fin a) (Fin 2)) :
    Matrix (Fin 2 × (B × K)) (Fin 2) ℂ :=
  recoveryLift (B := B) eA D * V

/-- The recovered Stinespring matrix is an isometry. -/
theorem recoveredIsometry_conjTranspose_mul {a : ℕ} (eA : A ≃ Fin a)
    (V : Matrix (B × A) (Fin 2) ℂ) (hV : Vᴴ * V = 1)
    (D : FiniteKrausChannel K (Fin a) (Fin 2)) :
    (recoveredIsometry eA V D)ᴴ * recoveredIsometry eA V D = 1 := by
  simp only [recoveredIsometry, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (recoveryLift (B := B) eA D)ᴴ
    (recoveryLift (B := B) eA D) V,
    recoveryLift_conjTranspose_mul, Matrix.one_mul, hV]

/-- The one-Kraus dilation channel of the recovered Alice channel. -/
noncomputable def recoveredDilationChannel {a : ℕ} (eA : A ≃ Fin a)
    (V : Matrix (B × A) (Fin 2) ℂ) (hV : Vᴴ * V = 1)
    (D : FiniteKrausChannel K (Fin a) (Fin 2)) :
    FiniteKrausChannel (Fin 1) (Fin 2) (Fin 2 × (B × K)) :=
  FiniteKrausChannel.ofIsometry (recoveredIsometry eA V D)
    (recoveredIsometry_conjTranspose_mul eA V hV D)

/-- Discarding the recovered dilation environment gives exactly the recovery
of the original `A` marginal. -/
theorem discardEnvironment_recoveredDilationChannel_action {a : ℕ}
    (eA : A ≃ Fin a)
    (V : Matrix (B × A) (Fin 2) ℂ) (hV : Vᴴ * V = 1)
    (D : FiniteKrausChannel K (Fin a) (Fin 2))
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ((FiniteKrausChannel.discardSecond (Fin 2) (B × K)).comp
        (recoveredDilationChannel eA V hV D)).action X =
      (D.comp ((FiniteKrausChannel.reindex eA).comp
        ((FiniteKrausChannel.discardFirst B A).comp
          (FiniteKrausChannel.ofIsometry V hV)))).action X := by
  rw [FiniteKrausChannel.comp_action,
    FiniteKrausChannel.discardSecond_action]
  simp only [recoveredDilationChannel,
    FiniteKrausChannel.ofIsometry_action, recoveredIsometry]
  have hreassociate :
      (recoveryLift (B := B) eA D * V) * X *
          (recoveryLift (B := B) eA D * V)ᴴ =
        recoveryLift (B := B) eA D * (V * X * Vᴴ) *
          (recoveryLift (B := B) eA D)ᴴ := by
    simp only [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hreassociate, discardEnvironment_recoveryLift_action]
  simp only [FiniteKrausChannel.comp_action,
    FiniteKrausChannel.ofIsometry_action]

/-- The complementary recovered dilation, followed by discarding the
recovery Kraus environment, is exactly the original `B` marginal. -/
theorem discardRecovery_recoveredDilationChannel_action {a : ℕ}
    (eA : A ≃ Fin a)
    (V : Matrix (B × A) (Fin 2) ℂ) (hV : Vᴴ * V = 1)
    (D : FiniteKrausChannel K (Fin a) (Fin 2))
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ((FiniteKrausChannel.discardSecond B K).comp
      ((FiniteKrausChannel.discardFirst (Fin 2) (B × K)).comp
        (recoveredDilationChannel eA V hV D))).action X =
      ((FiniteKrausChannel.discardSecond B A).comp
        (FiniteKrausChannel.ofIsometry V hV)).action X := by
  simp only [FiniteKrausChannel.comp_action,
    FiniteKrausChannel.discardSecond_action,
    FiniteKrausChannel.discardFirst_action,
    recoveredDilationChannel, FiniteKrausChannel.ofIsometry_action,
    recoveredIsometry]
  have hreassociate :
      (recoveryLift (B := B) eA D * V) * X *
          (recoveryLift (B := B) eA D * V)ᴴ =
        recoveryLift (B := B) eA D * (V * X * Vᴴ) *
          (recoveryLift (B := B) eA D)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hreassociate, discardRecovery_recoveryLift_action]

end RecoveredDilation

section MinimaxDomain

/-- Density matrices as a subset of the ambient real topological vector
space of complex matrices.  Keeping the ambient type makes Sion's theorem
directly applicable. -/
def densityMatrixSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {rho | rho.PosSemidef ∧ rho.trace = 1}

theorem mem_densityMatrixSet_iff {n : ℕ}
    {rho : Matrix (Fin n) (Fin n) ℂ} :
    rho ∈ densityMatrixSet n ↔ rho.PosSemidef ∧ rho.trace = 1 := Iff.rfl

/-- Bundle a member of the ambient density set in the repository's density
matrix structure. -/
def densityMatrixOfMem {n : ℕ} (rho : Matrix (Fin n) (Fin n) ℂ)
    (hrho : rho ∈ densityMatrixSet n) : DensityMatrix n where
  val := rho
  posSemidef := hrho.1
  trace_eq_one := hrho.2

@[simp]
theorem densityMatrixOfMem_val {n : ℕ}
    (rho : Matrix (Fin n) (Fin n) ℂ) (hrho : rho ∈ densityMatrixSet n) :
    (densityMatrixOfMem rho hrho).val = rho := rfl

/-- The positive-semidefinite cone is closed in finite complex matrix
space. -/
theorem isClosed_posSemidefSet (n : ℕ) :
    IsClosed {A : Matrix (Fin n) (Fin n) ℂ | A.PosSemidef} := by
  let quadratic (x : Fin n →₀ ℂ)
      (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
    x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj
  have hquadratic (x : Fin n →₀ ℂ) :
      Continuous (quadratic x) := by
    unfold quadratic
    simp only [Finsupp.sum]
    fun_prop
  have hnonneg (x : Fin n →₀ ℂ) :
      IsClosed {A : Matrix (Fin n) (Fin n) ℂ | 0 ≤ quadratic x A} := by
    have hset : {A : Matrix (Fin n) (Fin n) ℂ | 0 ≤ quadratic x A} =
        (fun A ↦ (quadratic x A).re) ⁻¹' Set.Ici 0 ∩
          (fun A ↦ (quadratic x A).im) ⁻¹' {0} := by
      ext A
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_Ici, Set.mem_singleton_iff, Complex.nonneg_iff, eq_comm]
    rw [hset]
    exact (isClosed_Ici.preimage (Complex.continuous_re.comp (hquadratic x))).inter
      (isClosed_singleton.preimage
        (Complex.continuous_im.comp (hquadratic x)))
  have hhermitian :
      IsClosed {A : Matrix (Fin n) (Fin n) ℂ | A.IsHermitian} := by
    change IsClosed {A : Matrix (Fin n) (Fin n) ℂ | Aᴴ = A}
    exact isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  have heq : {A : Matrix (Fin n) (Fin n) ℂ | A.PosSemidef} =
      {A | A.IsHermitian} ∩ ⋂ x : Fin n →₀ ℂ,
        {A | 0 ≤ quadratic x A} := by
    ext A
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.PosSemidef, quadratic]
  rw [heq]
  exact hhermitian.inter (isClosed_iInter hnonneg)

/-- The ambient density-matrix set is closed. -/
theorem isClosed_densityMatrixSet (n : ℕ) :
    IsClosed (densityMatrixSet n) := by
  have htrace :
      IsClosed {A : Matrix (Fin n) (Fin n) ℂ | A.trace = 1} :=
    isClosed_eq continuous_id.matrix_trace continuous_const
  exact (isClosed_posSemidefSet n).inter htrace

/-- The ambient density-matrix set is convex over the real scalars. -/
theorem convex_densityMatrixSet (n : ℕ) :
    Convex ℝ (densityMatrixSet n) := by
  intro A hA B hB a b ha hb hab
  constructor
  · exact (hA.1.smul ha).add (hB.1.smul hb)
  · simp only [Matrix.trace_add, Matrix.trace_smul, hA.2, hB.2]
    simpa [← Complex.ofReal_add, hab]

/-- Every density matrix is in the operator-norm unit ball. -/
theorem densityMatrixSet_subset_closedBall (n : ℕ) :
    densityMatrixSet n ⊆ Metric.closedBall 0 1 := by
  intro rho hrho
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [← mpow_one hrho.1]
  exact l2_opNorm_mpow_real_le_one hrho.1 hrho.2 (h := 1) zero_le_one

/-- The ambient density-matrix set is compact. -/
theorem isCompact_densityMatrixSet (n : ℕ) :
    IsCompact (densityMatrixSet n) :=
  (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℂ) 1).of_isClosed_subset
    (isClosed_densityMatrixSet n) (densityMatrixSet_subset_closedBall n)

end MinimaxDomain

section MinimaxSelection

variable {E : Type uE} [Fintype E] [DecidableEq E]

/-- Real overlap between a density matrix and the cross operator of a
Stinespring isometry with a fixed-environment identity dilation. -/
noncomputable def stinespringOverlap
    (W : Matrix (Fin 2 × E) (Fin 2) ℂ)
    (rho : Matrix (Fin 2) (Fin 2) ℂ)
    (eta : EuclideanSpace ℂ E) : ℝ :=
  ((rho * (Wᴴ * identityEnvironmentIsometry
    ((EuclideanSpace.equiv E ℂ) eta))).trace).re

theorem stinespringOverlap_density_combo
    (W : Matrix (Fin 2 × E) (Fin 2) ℂ)
    (rho sigma : Matrix (Fin 2) (Fin 2) ℂ)
    (eta : EuclideanSpace ℂ E) (a b : ℝ) :
    stinespringOverlap W (a • rho + b • sigma) eta =
      a * stinespringOverlap W rho eta +
        b * stinespringOverlap W sigma eta := by
  simp only [stinespringOverlap, Matrix.add_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul, Complex.add_re,
    Complex.real_smul, smul_eq_mul]
  simp [Complex.mul_re]

theorem identityEnvironmentIsometry_euclidean_combo
    (eta theta : EuclideanSpace ℂ E) (a b : ℝ) :
    identityEnvironmentIsometry
        ((EuclideanSpace.equiv E ℂ) (a • eta + b • theta)) =
      a • identityEnvironmentIsometry ((EuclideanSpace.equiv E ℂ) eta) +
        b • identityEnvironmentIsometry
          ((EuclideanSpace.equiv E ℂ) theta) := by
  ext qe q
  simp only [identityEnvironmentIsometry, map_add, map_smul,
    ContinuousLinearEquiv.coe_coe, Pi.add_apply, Pi.smul_apply,
    Matrix.add_apply, Matrix.smul_apply]
  by_cases h : qe.1 = q <;> simp [h]

theorem stinespringOverlap_environment_combo
    (W : Matrix (Fin 2 × E) (Fin 2) ℂ)
    (rho : Matrix (Fin 2) (Fin 2) ℂ)
    (eta theta : EuclideanSpace ℂ E) (a b : ℝ) :
    stinespringOverlap W rho (a • eta + b • theta) =
      a * stinespringOverlap W rho eta +
        b * stinespringOverlap W rho theta := by
  rw [stinespringOverlap, identityEnvironmentIsometry_euclidean_combo]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, Complex.add_re, Complex.real_smul, smul_eq_mul,
    stinespringOverlap]
  simp [Complex.mul_re]

theorem continuous_stinespringOverlap_density
    (W : Matrix (Fin 2 × E) (Fin 2) ℂ)
    (eta : EuclideanSpace ℂ E) :
    Continuous (fun rho : Matrix (Fin 2) (Fin 2) ℂ ↦
      stinespringOverlap W rho eta) := by
  unfold stinespringOverlap
  exact Complex.continuous_re.comp (continuous_id.matrix_mul continuous_const).matrix_trace

theorem continuous_stinespringOverlap_environment
    (W : Matrix (Fin 2 × E) (Fin 2) ℂ)
    (rho : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous (fun eta : EuclideanSpace ℂ E ↦
      stinespringOverlap W rho eta) := by
  have hJ : Continuous (fun eta : EuclideanSpace ℂ E ↦
      identityEnvironmentIsometry ((EuclideanSpace.equiv E ℂ) eta)) := by
    apply continuous_matrix
    intro qe q
    by_cases h : qe.1 = q
    · simp only [identityEnvironmentIsometry, h, if_true]
      fun_prop
    · simp only [identityEnvironmentIsometry, h, if_false]
      fun_prop
  unfold stinespringOverlap
  fun_prop

/-- Sion's minimax theorem turns a density-dependent environment vector
into one vector that works for every input density. -/
theorem exists_common_environment_of_pointwise
    (W : Matrix (Fin 2 × E) (Fin 2) ℂ) (c : ℝ)
    (hpointwise : ∀ rho ∈ densityMatrixSet 2,
      ∃ eta ∈ Metric.closedBall (0 : EuclideanSpace ℂ E) 1,
        c ≤ stinespringOverlap W rho eta) :
    ∃ eta ∈ Metric.closedBall (0 : EuclideanSpace ℂ E) 1,
      ∀ rho ∈ densityMatrixSet 2,
        c ≤ stinespringOverlap W rho eta := by
  let X : Set (Matrix (Fin 2) (Fin 2) ℂ) := densityMatrixSet 2
  let Y : Set (EuclideanSpace ℂ E) := Metric.closedBall 0 1
  let f : Matrix (Fin 2) (Fin 2) ℂ → EuclideanSpace ℂ E → ℝ :=
    stinespringOverlap W
  have hXnonempty : X.Nonempty := by
    refine ⟨qubitZeroDensity.val, ?_⟩
    exact ⟨qubitZeroDensity.posSemidef, qubitZeroDensity.trace_eq_one⟩
  have hYnonempty : Y.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hXconvex : Convex ℝ X := convex_densityMatrixSet 2
  have hYconvex : Convex ℝ Y := convex_closedBall 0 1
  have hXcompact : IsCompact X := isCompact_densityMatrixSet 2
  have hYcompact : IsCompact Y := isCompact_closedBall 0 1
  have hfy : ∀ eta ∈ Y,
      LowerSemicontinuousOn (fun rho ↦ f rho eta) X := by
    intro eta _heta
    exact (continuous_stinespringOverlap_density W eta).lowerSemicontinuous.lowerSemicontinuousOn X
  have hfy' : ∀ eta ∈ Y,
      QuasiconvexOn ℝ X (fun rho ↦ f rho eta) := by
    intro eta _heta
    apply ConvexOn.quasiconvexOn
    refine ⟨hXconvex, ?_⟩
    intro rho hrho sigma hsigma a b ha hb hab
    dsimp only [f]
    rw [stinespringOverlap_density_combo]
    simp only [smul_eq_mul, le_refl]
  have hfx : ∀ rho ∈ X,
      UpperSemicontinuousOn (fun eta ↦ f rho eta) Y := by
    intro rho _hrho
    exact (continuous_stinespringOverlap_environment W rho).upperSemicontinuous.upperSemicontinuousOn Y
  have hfx' : ∀ rho ∈ X,
      QuasiconcaveOn ℝ Y (fun eta ↦ f rho eta) := by
    intro rho _hrho
    apply ConcaveOn.quasiconcaveOn
    refine ⟨hYconvex, ?_⟩
    intro eta heta theta htheta a b ha hb hab
    dsimp only [f]
    rw [stinespringOverlap_environment_combo]
    simp only [smul_eq_mul, le_refl]
  obtain ⟨rho0, hrho0, eta0, heta0, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn hXnonempty hXconvex hXcompact hfy hfy'
      hYconvex hYnonempty hYcompact hfx hfx'
  refine ⟨eta0, heta0, ?_⟩
  obtain ⟨etaForRho0, hetaForRho0, hpoint⟩ :=
    hpointwise rho0 hrho0
  intro rho hrho
  exact hpoint.trans (hsaddle rho hrho etaForRho0 hetaForRho0)

end MinimaxSelection

section PureTargetTraceBound

variable {d : ℕ}

/-- Signed diagonal weights pair with a matrix by at most their `ℓ1` mass
times the Euclidean operator norm. -/
theorem norm_trace_realDiagonal_mul_le (w : Fin d → ℝ)
    (B : Matrix (Fin d) (Fin d) ℂ) :
    ‖(Matrix.diagonal (fun i ↦ (w i : ℂ)) * B).trace‖ ≤
      (∑ i, |w i|) * ‖B‖ := by
  rw [Matrix.trace]
  calc
    _ ≤ ∑ i, ‖(Matrix.diagonal (fun i ↦ (w i : ℂ)) * B) i i‖ :=
      norm_sum_le _ _
    _ = ∑ i, |w i| * ‖B i i‖ := by
      apply Finset.sum_congr rfl
      intro i _hi
      simp [Matrix.mul_apply, Matrix.diagonal]
    _ ≤ ∑ i, |w i| * ‖B‖ := by
      exact Finset.sum_le_sum fun i _hi ↦
        mul_le_mul_of_nonneg_left (norm_entry_le_l2_opNorm B i i)
          (abs_nonneg _)
    _ = (∑ i, |w i|) * ‖B‖ := by rw [Finset.sum_mul]

/-- Trace-norm/operator-norm duality for a Hermitian matrix, in the one
direction needed for the pure-target estimate. -/
theorem norm_trace_mul_hermitian_le
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (S : Matrix (Fin d) (Fin d) ℂ) :
    ‖(S * A).trace‖ ≤ hermitianTraceNorm A hA * ‖S‖ := by
  let U := hA.eigenvectorUnitary
  let D : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal fun i ↦ (hA.eigenvalues i : ℂ)
  have htrace :
      (S * ((U : Matrix (Fin d) (Fin d) ℂ) * D * star U)).trace =
        (D * (star U * S * U)).trace := by
    calc
      _ = ((S * (U : Matrix (Fin d) (Fin d) ℂ)) *
          (D * star U)).trace := by simp only [Matrix.mul_assoc]
      _ = ((D * star U) *
          (S * (U : Matrix (Fin d) (Fin d) ℂ))).trace :=
        Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have hspec :
      A = (U : Matrix (Fin d) (Fin d) ℂ) * D * star U := by
    simpa [U, D, Function.comp_def] using hA.spectral_theorem
  calc
    ‖(S * A).trace‖ =
        ‖(S * ((U : Matrix (Fin d) (Fin d) ℂ) * D * star U)).trace‖ := by
      rw [hspec]
    _ =
        ‖(D * (star U * S * U)).trace‖ := congrArg norm htrace
    _ ≤ (∑ i, |hA.eigenvalues i|) * ‖star U * S * U‖ :=
      norm_trace_realDiagonal_mul_le hA.eigenvalues
        (star (U : Matrix (Fin d) (Fin d) ℂ) * S * U)
    _ = hermitianTraceNorm A hA * ‖S‖ := by
      have hnorm :
          ‖((star U : Matrix.unitaryGroup (Fin d) ℂ) :
              Matrix (Fin d) (Fin d) ℂ) * S * U‖ = ‖S‖ := by
        simpa only [Unitary.coe_star] using
          (l2_opNorm_star_unitary_mul_mul U S)
      rw [hnorm]
      rfl

/-- Density matrix of a normalized pure vector. -/
noncomputable def pureDensityMatrix (psi : Fin d → ℂ)
    (hpsi : star psi ⬝ᵥ psi = 1) : DensityMatrix d where
  val := Matrix.vecMulVec psi (star psi)
  posSemidef := Matrix.posSemidef_vecMulVec_self_star psi
  trace_eq_one := by
    rw [Matrix.trace_vecMulVec, dotProduct_comm]
    exact hpsi

@[simp]
theorem pureDensityMatrix_val (psi : Fin d → ℂ)
    (hpsi : star psi ⬝ᵥ psi = 1) :
    (pureDensityMatrix psi hpsi).val =
      Matrix.vecMulVec psi (star psi) := rfl

/-- Pairing a state with a normalized pure projector is at least
`1 - distance/2`.  This is the pure-target Fuchs--van de Graaf direction,
proved directly from trace-norm duality. -/
theorem one_sub_pureExpectation_le_half_traceDistance
    (sigma : DensityMatrix d) (psi : Fin d → ℂ)
    (hpsi : star psi ⬝ᵥ psi = 1) :
    1 - ((Matrix.vecMulVec psi (star psi) * sigma.val).trace).re ≤
      densityTraceDistance sigma (pureDensityMatrix psi hpsi) / 2 := by
  let P : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.vecMulVec psi (star psi)
  let A : Matrix (Fin d) (Fin d) ℂ := sigma.val - P
  have hP2 : P * P = P := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    calc
      (∑ k, psi i * star (psi k) * (psi k * star (psi j))) =
          psi i * (∑ k, star (psi k) * psi k) * star (psi j) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _hk
        ring
      _ = psi i * star (psi j) := by
        have hsum : ∑ k, star (psi k) * psi k = 1 := by
          simpa [dotProduct] using hpsi
        rw [hsum, mul_one]
  have hPherm : P.IsHermitian :=
    (Matrix.posSemidef_vecMulVec_self_star psi).isHermitian
  let S : Matrix (Fin d) (Fin d) ℂ := 1 - P - P
  have hSherm : S.IsHermitian :=
    (Matrix.isHermitian_one.sub hPherm).sub hPherm
  have hSsq : Sᴴ * S = 1 := by
    rw [hSherm.eq]
    change (1 - P - P) * (1 - P - P) = 1
    calc
      _ = 1 - P - P - P - P +
          (P * P + P * P + P * P + P * P) := by
        noncomm_ring
      _ = 1 := by rw [hP2]; module
  have hSnorm : ‖S‖ ≤ 1 :=
    l2_opNorm_le_one_of_conjTranspose_mul S hSsq
  have hA : A.IsHermitian := sigma.posSemidef.isHermitian.sub hPherm
  have htraceP : P.trace = 1 := by
    change (Matrix.vecMulVec psi (star psi)).trace = 1
    rw [Matrix.trace_vecMulVec, dotProduct_comm]
    exact hpsi
  have htraceIdentity :
      ((S * A).trace).re =
        2 * (1 - ((P * sigma.val).trace).re) := by
    change (((1 - P - P) * (sigma.val - P)).trace).re = _
    have hexpand :
        (1 - P - P) * (sigma.val - P) =
          sigma.val + P - (P * sigma.val + P * sigma.val) := by
      calc
        _ = sigma.val - P - P * sigma.val - P * sigma.val +
            (P * P + P * P) := by noncomm_ring
        _ = sigma.val + P - (P * sigma.val + P * sigma.val) := by
          rw [hP2]
          module
    rw [hexpand, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_add, sigma.trace_eq_one, htraceP]
    norm_num
    ring
  unfold densityTraceDistance
  change 1 - ((P * sigma.val).trace).re ≤
    hermitianTraceNorm A hA / 2
  have hdual : ‖(S * A).trace‖ ≤ hermitianTraceNorm A hA := by
    calc
      ‖(S * A).trace‖ ≤ hermitianTraceNorm A hA * ‖S‖ :=
        norm_trace_mul_hermitian_le A hA S
      _ ≤ hermitianTraceNorm A hA * 1 :=
        mul_le_mul_of_nonneg_left hSnorm
          (hermitianTraceNorm_nonneg A hA)
      _ = hermitianTraceNorm A hA := mul_one _
  have hre := (Complex.re_le_norm (S * A).trace).trans hdual
  linarith [htraceIdentity]

end PureTargetTraceBound

section ReindexTraceDistance

/-- Matrix trace is invariant under reindexing by a basis equivalence. -/
theorem trace_reindex_equiv {n m : ℕ}
    (e : Fin n ≃ Fin m) (A : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.reindex e e A).trace = A.trace := by
  rw [Matrix.reindex_apply, Matrix.trace, Matrix.trace]
  exact e.symm.sum_comp (fun i ↦ A i i)

/-- Bundled density matrix obtained by reindexing a basis equivalence. -/
noncomputable def reindexDensityMatrix {n m : ℕ}
    (e : Fin n ≃ Fin m) (rho : DensityMatrix n) : DensityMatrix m where
  val := Matrix.reindex e e rho.val
  posSemidef := by
    rw [Matrix.reindex_apply]
    exact rho.posSemidef.submatrix e.symm
  trace_eq_one := (trace_reindex_equiv e rho.val).trans rho.trace_eq_one

@[simp]
theorem reindexDensityMatrix_val {n m : ℕ}
    (e : Fin n ≃ Fin m) (rho : DensityMatrix n) :
    (reindexDensityMatrix e rho).val = Matrix.reindex e e rho.val := rfl

/-- Hermitian trace norm is invariant under a basis reindexing. -/
theorem hermitianTraceNorm_reindex {n m : ℕ}
    (e : Fin n ≃ Fin m) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) :
    hermitianTraceNorm (Matrix.reindex e e A)
        (by rw [Matrix.reindex_apply]; exact hA.submatrix e.symm) =
      hermitianTraceNorm A hA := by
  have hnm : n = m := by
    simpa using Fintype.card_congr e
  subst m
  have hreindexHerm :
      (Matrix.reindex e e A).IsHermitian := by
    rw [Matrix.reindex_apply]
    exact hA.submatrix e.symm
  have hchar : (Matrix.reindex e e A).charpoly = A.charpoly :=
    Matrix.charpoly_reindex e A
  have heigen : hreindexHerm.eigenvalues = hA.eigenvalues :=
    (hreindexHerm.eigenvalues_eq_eigenvalues_iff hA).2 hchar
  unfold hermitianTraceNorm
  simpa only [heigen]

/-- Full trace distance is invariant under a basis reindexing. -/
theorem densityTraceDistance_reindex {n m : ℕ}
    (e : Fin n ≃ Fin m) (rho sigma : DensityMatrix n) :
    densityTraceDistance (reindexDensityMatrix e rho)
        (reindexDensityMatrix e sigma) =
      densityTraceDistance rho sigma := by
  unfold densityTraceDistance
  have hsub :
      (reindexDensityMatrix e rho).val -
          (reindexDensityMatrix e sigma).val =
        Matrix.reindex e e (rho.val - sigma.val) := by
    ext i j
    rfl
  change hermitianTraceNorm
      ((reindexDensityMatrix e rho).val -
        (reindexDensityMatrix e sigma).val) _ = _
  simp only [hsub]
  apply hermitianTraceNorm_reindex e (rho.val - sigma.val)
    (density_sub_isHermitian rho sigma)

end ReindexTraceDistance

section PurificationOverlap

/-- Amplifying the identity channel by an identity reference fixes every
density matrix. -/
theorem identity_amplifiedMapDensity (referenceDim : ℕ)
    (rho : DensityMatrix (2 * referenceDim)) :
    (FiniteKrausChannel.identity :
      FiniteKrausChannel (Fin 1) (Fin 2) (Fin 2)).amplifiedMapDensity
        referenceDim rho = rho := by
  apply DensityMatrix.ext_val
  rw [FiniteKrausChannel.amplifiedMapDensity_val]
  change reindexProductMatrix
      (((FiniteKrausChannel.identity :
          FiniteKrausChannel (Fin 1) (Fin 2) (Fin 2)).tensor
        (FiniteKrausChannel.identity : FiniteKrausChannel (Fin 1)
          (Fin referenceDim) (Fin referenceDim))).action
        (productMatrixOfReindexed rho.val)) = rho.val
  rw [FiniteKrausChannel.tensor_identity_action_eq_of_action_eq
    (FiniteKrausChannel.identity :
      FiniteKrausChannel (Fin 1) (Fin 2) (Fin 2))
    (FiniteKrausChannel.identity :
      FiniteKrausChannel (Fin 1) (Fin 2) (Fin 2))
    (fun M ↦ rfl)]
  have haction :
      ((FiniteKrausChannel.identity :
          FiniteKrausChannel (Fin 1) (Fin 2) (Fin 2)).tensor
        (FiniteKrausChannel.identity : FiniteKrausChannel (Fin 1)
          (Fin referenceDim) (Fin referenceDim))).action
        (productMatrixOfReindexed rho.val) =
          productMatrixOfReindexed rho.val := by
    ext p p'
    rcases p with ⟨q, r⟩
    rcases p' with ⟨q', r'⟩
    erw [FiniteKrausChannel.tensor_identity_action_apply,
      FiniteKrausChannel.identity_action]
  rw [haction, reindexProductMatrix_productMatrixOfReindexed]

/-- The canonical purification vector, reindexed to the standard `Fin`
basis used by the full-diamond predicate. -/
noncomputable def reindexedPurificationVector (rho : DensityMatrix 2) :
    Fin (2 * 2) → ℂ :=
  fun i ↦ purificationVector rho (finProdFinEquiv.symm i)

/-- Reindexing preserves normalization of the canonical purification. -/
theorem reindexedPurificationVector_normalized (rho : DensityMatrix 2) :
    star (reindexedPurificationVector rho) ⬝ᵥ
        reindexedPurificationVector rho = 1 := by
  rw [dotProduct_comm, ← Matrix.trace_vecMulVec]
  change (reindexProductMatrix (purificationPureMatrix rho)).trace = 1
  exact (trace_reindexProductMatrix _).trans
    (trace_purificationPureMatrix rho)

/-- The rank-one density of the reindexed purification vector is the
canonical bundled purification density. -/
theorem pureDensityMatrix_reindexedPurificationVector
    (rho : DensityMatrix 2) :
    pureDensityMatrix (reindexedPurificationVector rho)
        (reindexedPurificationVector_normalized rho) =
      purificationDensity rho := by
  apply DensityMatrix.ext_val
  ext i j
  rfl

/-- The branch of the amplified Stinespring output with environment label
`e`. -/
noncomputable def purificationBranch
    (W : Matrix (Fin 2 × E) (Fin 2) ℂ) (rho : DensityMatrix 2)
    (e : E) : Fin 2 × Fin 2 → ℂ :=
  fun qr ↦ ∑ i, W (qr.1, e) i * purificationVector rho (i, qr.2)

/-- Overlap of the identity purification with one environment branch of
the recovered dilation. -/
noncomputable def purificationEnvironmentAmplitude
    (W : Matrix (Fin 2 × E) (Fin 2) ℂ) (rho : DensityMatrix 2)
    (e : E) : ℂ :=
  star (purificationVector rho) ⬝ᵥ purificationBranch W rho e

/-- Amplifying the retained channel on a canonical purification gives the
sum of the rank-one environment branches, in the explicit product basis. -/
theorem amplifiedDiscardedIsometry_purification_productMatrix
    (W : Matrix (Fin 2 × E) (Fin 2) ℂ) (hW : Wᴴ * W = 1)
    (rho : DensityMatrix 2) :
    productMatrixOfReindexed
        (((FiniteKrausChannel.discardSecond (Fin 2) E).comp
            (FiniteKrausChannel.ofIsometry W hW)).amplifiedMapDensity 2
          (purificationDensity rho)).val =
      ∑ e, Matrix.vecMulVec (purificationBranch W rho e)
        (star (purificationBranch W rho e)) := by
  rw [FiniteKrausChannel.amplifiedMapDensity_val,
    productMatrixOfReindexed_reindexProductMatrix]
  have hinput :
      productMatrixOfReindexed (purificationDensity rho).val =
        purificationPureMatrix rho := by
    rw [purificationDensity_val]
    exact productMatrixOfReindexed_reindexProductMatrix _
  rw [hinput]
  ext qr qr'
  rcases qr with ⟨q, r⟩
  rcases qr' with ⟨q', r'⟩
  erw [FiniteKrausChannel.tensor_identity_action_apply,
    FiniteKrausChannel.comp_action,
    FiniteKrausChannel.discardSecond_action,
    FiniteKrausChannel.ofIsometry_action]
  simp only [Matrix.sum_apply, environmentPartialTrace_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply,
    purificationPureMatrix, Matrix.vecMulVec_apply,
    Pi.star_apply, purificationBranch]
  apply Finset.sum_congr rfl
  intro e _he
  have hstar :
      star (∑ j, W (q', e) j * purificationVector rho (j, r')) =
        ∑ j, star (purificationVector rho (j, r')) *
          star (W (q', e) j) := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    simp only [star_mul]
  rw [hstar]
  calc
    (∑ x, (∑ j, W (q, e) j *
        (purificationVector rho (j, r) *
          star (purificationVector rho (x, r')))) *
        star (W (q', e) x)) =
        ∑ x, ∑ j,
          (W (q, e) j * purificationVector rho (j, r)) *
            (star (purificationVector rho (x, r')) *
              star (W (q', e) x)) := by
      apply Finset.sum_congr rfl
      intro x _hx
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _hj
      ring
    _ = ∑ j, ∑ x,
          (W (q, e) j * purificationVector rho (j, r)) *
            (star (purificationVector rho (x, r')) *
              star (W (q', e) x)) := Finset.sum_comm
    _ = ∑ j, (W (q, e) j * purificationVector rho (j, r)) *
          ∑ x, star (purificationVector rho (x, r')) *
            star (W (q', e) x) := by
      apply Finset.sum_congr rfl
      intro j _hj
      rw [Finset.mul_sum]
    _ = (∑ j, W (q, e) j * purificationVector rho (j, r)) *
          ∑ x, star (purificationVector rho (x, r')) *
            star (W (q', e) x) := by
      rw [Finset.sum_mul]

/-- Trace pairing of two pure projectors is the squared modulus of their
vector overlap. -/
theorem trace_vecMulVec_mul_vecMulVec
    {I : Type*} [Fintype I]
    (x y : I → ℂ) :
    (Matrix.vecMulVec x (star x) *
        Matrix.vecMulVec y (star y)).trace =
      (star x ⬝ᵥ y) * star (star x ⬝ᵥ y) := by
  have hmul :
      Matrix.vecMulVec x (star x) *
          Matrix.vecMulVec y (star y) =
        (star x ⬝ᵥ y) • Matrix.vecMulVec x (star y) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.smul_apply, smul_eq_mul, Pi.star_apply, dotProduct]
    calc
      (∑ k, x i * star (x k) * (y k * star (y j))) =
          ∑ k, (star (x k) * y k) * (x i * star (y j)) := by
        apply Finset.sum_congr rfl
        intro k _hk
        ring
      _ = (∑ k, star (x k) * y k) * (x i * star (y j)) := by
        rw [Finset.sum_mul]
  rw [hmul, Matrix.trace_smul, Matrix.trace_vecMulVec]
  congr 1
  change (∑ i, x i * star (y i)) =
    star (∑ i, star (x i) * y i)
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  simp only [star_mul, star_star]
  ring

/-- The pure-target expectation of the retained amplified output is the
sum of squared environment-branch overlaps. -/
theorem purificationExpectation_eq_sum_normSq
    (W : Matrix (Fin 2 × E) (Fin 2) ℂ) (hW : Wᴴ * W = 1)
    (rho : DensityMatrix 2) :
    ((Matrix.vecMulVec (reindexedPurificationVector rho)
          (star (reindexedPurificationVector rho)) *
        (((FiniteKrausChannel.discardSecond (Fin 2) E).comp
            (FiniteKrausChannel.ofIsometry W hW)).amplifiedMapDensity 2
          (purificationDensity rho)).val).trace).re =
      ∑ e, ‖purificationEnvironmentAmplitude W rho e‖ ^ 2 := by
  have hmatrix :
      Matrix.vecMulVec (reindexedPurificationVector rho)
          (star (reindexedPurificationVector rho)) =
        reindexProductMatrix (purificationPureMatrix rho) := by
    ext i j
    rfl
  rw [hmatrix]
  have hout := amplifiedDiscardedIsometry_purification_productMatrix
    W hW rho
  have hout' :
      (((FiniteKrausChannel.discardSecond (Fin 2) E).comp
          (FiniteKrausChannel.ofIsometry W hW)).amplifiedMapDensity 2
        (purificationDensity rho)).val =
        reindexProductMatrix
          (∑ e, Matrix.vecMulVec (purificationBranch W rho e)
            (star (purificationBranch W rho e))) := by
    rw [← hout, reindexProductMatrix_productMatrixOfReindexed]
  rw [hout']
  change
    ((reindexProductMatrix
      (purificationPureMatrix rho *
        (∑ e, Matrix.vecMulVec (purificationBranch W rho e)
          (star (purificationBranch W rho e))))).trace).re = _
  rw [trace_reindexProductMatrix, Matrix.mul_sum, Matrix.trace_sum,
    purificationPureMatrix]
  simp_rw [trace_vecMulVec_mul_vecMulVec]
  simp only [purificationEnvironmentAmplitude]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro e _he
  change
    ((purificationEnvironmentAmplitude W rho e) *
        star (purificationEnvironmentAmplitude W rho e)).re = _
  rw [Complex.star_def]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rfl

/-- The branch amplitudes pair with an environment vector exactly as the
matrix cross-overlap used in Sion's theorem. -/
theorem star_purificationEnvironmentAmplitude
    (W : Matrix (Fin 2 × E) (Fin 2) ℂ) (rho : DensityMatrix 2)
    (e : E) :
    star (purificationEnvironmentAmplitude W rho e) =
      ∑ q, ∑ i, rho.val q i * star (W (q, e) i) := by
  unfold purificationEnvironmentAmplitude purificationBranch dotProduct
  rw [star_sum]
  simp only [star_mul, star_star, star_sum, Pi.star_apply]
  rw [Fintype.sum_prod_type]
  calc
    (∑ q, ∑ r,
        (∑ i, star (purificationVector rho (i, r)) *
            star (W (q, e) i)) *
          purificationVector rho (q, r)) =
        ∑ q, ∑ r,
        purificationVector rho (q, r) *
          ∑ i, star (purificationVector rho (i, r)) *
            star (W (q, e) i) := by
      apply Finset.sum_congr rfl
      intro q _hq
      apply Finset.sum_congr rfl
      intro r _hr
      ring
    _ =
        ∑ q, ∑ r, ∑ i,
          (purificationVector rho (q, r) *
            star (purificationVector rho (i, r))) *
              star (W (q, e) i) := by
      apply Finset.sum_congr rfl
      intro q _hq
      apply Finset.sum_congr rfl
      intro r _hr
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ = ∑ q, ∑ i, ∑ r,
          (purificationVector rho (q, r) *
            star (purificationVector rho (i, r))) *
              star (W (q, e) i) := by
      apply Finset.sum_congr rfl
      intro q _hq
      exact Finset.sum_comm
    _ = ∑ q, ∑ i,
          (∑ r, purificationVector rho (q, r) *
            star (purificationVector rho (i, r))) *
              star (W (q, e) i) := by
      apply Finset.sum_congr rfl
      intro q _hq
      apply Finset.sum_congr rfl
      intro i _hi
      rw [Finset.sum_mul]
    _ = ∑ q, ∑ i, rho.val q i * star (W (q, e) i) := by
      apply Finset.sum_congr rfl
      intro q _hq
      apply Finset.sum_congr rfl
      intro i _hi
      have hmarg := congrFun (congrFun
        (environmentPartialTrace_purificationPureMatrix rho) q) i
      simp only [environmentPartialTrace_apply, purificationPureMatrix,
        Matrix.vecMulVec_apply, Pi.star_apply] at hmarg
      rw [hmarg]

theorem stinespringOverlap_eq_environmentAmplitude
    (W : Matrix (Fin 2 × E) (Fin 2) ℂ) (rho : DensityMatrix 2)
    (eta : EuclideanSpace ℂ E) :
    stinespringOverlap W rho.val eta =
      (∑ e, star (purificationEnvironmentAmplitude W rho e) *
        ((EuclideanSpace.equiv E ℂ) eta) e).re := by
  simp_rw [star_purificationEnvironmentAmplitude]
  rw [stinespringOverlap, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply,
    identityEnvironmentIsometry]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply congrArg Complex.re
  calc
    (∑ i, ∑ x, ∑ qe, rho.val i x *
        (star (W qe x) *
          if qe.1 = i then ((EuclideanSpace.equiv E ℂ) eta) qe.2 else 0)) =
        ∑ i, ∑ x, ∑ e, rho.val i x *
          (star (W (i, e) x) *
            ((EuclideanSpace.equiv E ℂ) eta) e) := by
      apply Finset.sum_congr rfl
      intro i _hi
      apply Finset.sum_congr rfl
      intro x _hx
      rw [Fintype.sum_prod_type]
      simp
    _ = ∑ i, ∑ x, ∑ e,
          (rho.val i x * star (W (i, e) x)) *
            ((EuclideanSpace.equiv E ℂ) eta) e := by
      apply Finset.sum_congr rfl
      intro i _hi
      apply Finset.sum_congr rfl
      intro x _hx
      apply Finset.sum_congr rfl
      intro e _he
      ring
    _ = ∑ i, ∑ e, ∑ x,
          (rho.val i x * star (W (i, e) x)) *
            ((EuclideanSpace.equiv E ℂ) eta) e := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact Finset.sum_comm
    _ = ∑ e, ∑ i, ∑ x,
          (rho.val i x * star (W (i, e) x)) *
            ((EuclideanSpace.equiv E ℂ) eta) e := Finset.sum_comm

/-- Full-diamond correctness of the retained channel supplies, for each
input density, an environment vector with the KSW overlap lower bound. -/
theorem exists_pointwise_environment_of_correctness
    (W : Matrix (Fin 2 × E) (Fin 2) ℂ) (hW : Wᴴ * W = 1)
    (epsilon : ℝ) (hepsilon : 0 ≤ epsilon) (hepsilonOne : epsilon ≤ 1)
    (hcorrect : FiniteKrausChannel.FullDiamondErrorAtMost
      ((FiniteKrausChannel.discardSecond (Fin 2) E).comp
        (FiniteKrausChannel.ofIsometry W hW))
      (FiniteKrausChannel.identity :
        FiniteKrausChannel (Fin 1) (Fin 2) (Fin 2)) epsilon)
    (rho : DensityMatrix 2) :
    ∃ eta ∈ Metric.closedBall (0 : EuclideanSpace ℂ E) 1,
      1 - epsilon / 2 ≤ stinespringOverlap W rho.val eta := by
  let Phi := (FiniteKrausChannel.discardSecond (Fin 2) E).comp
    (FiniteKrausChannel.ofIsometry W hW)
  let sigma := Phi.amplifiedMapDensity 2 (purificationDensity rho)
  have hdist := hcorrect.2 2 (by norm_num) (purificationDensity rho)
  rw [identity_amplifiedMapDensity] at hdist
  have hpure := one_sub_pureExpectation_le_half_traceDistance sigma
    (reindexedPurificationVector rho)
    (reindexedPurificationVector_normalized rho)
  rw [pureDensityMatrix_reindexedPurificationVector] at hpure
  have hexpect :
      1 - epsilon / 2 ≤
        ((Matrix.vecMulVec (reindexedPurificationVector rho)
          (star (reindexedPurificationVector rho)) * sigma.val).trace).re := by
    linarith
  have hsum :
      1 - epsilon / 2 ≤
        ∑ e, ‖purificationEnvironmentAmplitude W rho e‖ ^ 2 := by
    rw [← purificationExpectation_eq_sum_normSq W hW rho]
    exact hexpect
  obtain ⟨eta, heta, halign⟩ :=
    exists_closedBall_inner_eq_sqrt_sum_norm_sq
      (purificationEnvironmentAmplitude W rho)
  refine ⟨eta, heta, ?_⟩
  rw [stinespringOverlap_eq_environmentAmplitude, halign]
  simp only [Complex.ofReal_re]
  have hc0 : 0 ≤ 1 - epsilon / 2 := by linarith
  have hc1 : 1 - epsilon / 2 ≤ 1 := by linarith
  exact (Real.le_sqrt_self_iff.mpr hc1).trans
    (Real.sqrt_le_sqrt hsum)

/-- A common unit-ball environment vector with positive overlap can be
normalized to a unit vector without decreasing any overlap. -/
theorem normalize_common_environment
    (W : Matrix (Fin 2 × E) (Fin 2) ℂ) (c : ℝ) (hc : 0 < c)
    (eta : EuclideanSpace ℂ E)
    (heta : eta ∈ Metric.closedBall (0 : EuclideanSpace ℂ E) 1)
    (hoverlap : ∀ rho : DensityMatrix 2,
      c ≤ stinespringOverlap W rho.val eta) :
    ∃ etaUnit : E → ℂ,
      (∑ e, star (etaUnit e) * etaUnit e = 1) ∧
      ∀ rho : DensityMatrix 2,
        c ≤ ((rho.val * (Wᴴ *
          identityEnvironmentIsometry etaUnit)).trace).re := by
  have hetaNonzero : eta ≠ 0 := by
    intro hetaZero
    have hzero := hoverlap qubitZeroDensity
    rw [hetaZero] at hzero
    have hz : stinespringOverlap W qubitZeroDensity.val
        (0 : EuclideanSpace ℂ E) = 0 := by
      rw [stinespringOverlap_eq_environmentAmplitude]
      simp
    rw [hz] at hzero
    linarith
  have hetaNormPos : 0 < ‖eta‖ := norm_pos_iff.mpr hetaNonzero
  have hetaNormLe : ‖eta‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using heta
  let etaNorm : EuclideanSpace ℂ E := (‖eta‖⁻¹ : ℝ) • eta
  let etaUnit : E → ℂ := (EuclideanSpace.equiv E ℂ) etaNorm
  have hnormUnit : ‖etaNorm‖ = 1 := by
    simp [etaNorm, norm_smul, norm_inv, hetaNormPos.ne']
  refine ⟨etaUnit, ?_, ?_⟩
  · have hsq := EuclideanSpace.norm_sq_eq etaNorm
    rw [hnormUnit] at hsq
    change ∑ e, star (etaUnit e) * etaUnit e = 1
    calc
      (∑ e, star (etaUnit e) * etaUnit e) =
          ∑ e, (‖etaUnit e‖ ^ 2 : ℂ) := by
        apply Finset.sum_congr rfl
        intro e _he
        simpa [Complex.normSq_eq_norm_sq] using
          (Complex.normSq_eq_conj_mul_self (z := etaUnit e)).symm
      _ = ((∑ e, ‖etaUnit e‖ ^ 2 : ℝ) : ℂ) := by simp
      _ = 1 := by
        have hcoord : ∀ e, etaUnit e = etaNorm e := fun e ↦ rfl
        simp_rw [hcoord]
        rw [← hsq]
        norm_num
  · intro rho
    have hraw := hoverlap rho
    have hscale :
        stinespringOverlap W rho.val etaNorm =
          ‖eta‖⁻¹ * stinespringOverlap W rho.val eta := by
      have hcombo := stinespringOverlap_environment_combo W rho.val
        eta (0 : EuclideanSpace ℂ E) ‖eta‖⁻¹ 0
      simpa [etaNorm] using hcombo
    change c ≤ stinespringOverlap W rho.val etaNorm
    rw [hscale]
    have hinvOne : 1 ≤ ‖eta‖⁻¹ := (one_le_inv₀ hetaNormPos).2 hetaNormLe
    have hrawNonneg : 0 ≤ stinespringOverlap W rho.val eta :=
      le_trans hc.le hraw
    exact hraw.trans (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hinvOne hrawNonneg)

/-- Identity-target KSW continuity in operator norm, specialized to the
finite qubit input used by the routing theorem. -/
theorem exists_unit_environment_close
    (W : Matrix (Fin 2 × E) (Fin 2) ℂ) (hW : Wᴴ * W = 1)
    (epsilon : ℝ) (hepsilon : 0 ≤ epsilon) (hepsilonOne : epsilon < 1)
    (hcorrect : FiniteKrausChannel.FullDiamondErrorAtMost
      ((FiniteKrausChannel.discardSecond (Fin 2) E).comp
        (FiniteKrausChannel.ofIsometry W hW))
      (FiniteKrausChannel.identity :
        FiniteKrausChannel (Fin 1) (Fin 2) (Fin 2)) epsilon) :
    ∃ eta : E → ℂ,
      (∑ e, star (eta e) * eta e = 1) ∧
      ‖W - identityEnvironmentIsometry eta‖ ≤ Real.sqrt epsilon := by
  have hepsilonLe : epsilon ≤ 1 := hepsilonOne.le
  have hpoint : ∀ rho ∈ densityMatrixSet 2,
      ∃ eta ∈ Metric.closedBall (0 : EuclideanSpace ℂ E) 1,
        1 - epsilon / 2 ≤ stinespringOverlap W rho eta := by
    intro rho hrho
    simpa only [densityMatrixOfMem_val] using
      exists_pointwise_environment_of_correctness W hW epsilon hepsilon
        hepsilonLe hcorrect (densityMatrixOfMem rho hrho)
  obtain ⟨eta, heta, hcommon⟩ :=
    exists_common_environment_of_pointwise W (1 - epsilon / 2) hpoint
  have hc : 0 < 1 - epsilon / 2 := by linarith
  obtain ⟨etaUnit, hetaUnit, hoverlap⟩ :=
    normalize_common_environment W (1 - epsilon / 2) hc eta heta
      (fun rho ↦ hcommon rho.val ⟨rho.posSemidef, rho.trace_eq_one⟩)
  refine ⟨etaUnit, hetaUnit, ?_⟩
  exact l2_opNorm_sub_le_sqrt_of_density_overlap W
    (identityEnvironmentIsometry etaUnit) hW
    (identityEnvironmentIsometry_conjTranspose_mul etaUnit hetaUnit)
    epsilon hepsilon hoverlap

end PurificationOverlap

section InformationDisturbanceConclusion

universe uA' uB' uK'

variable {A : Type uA'} {B : Type uB'} {K : Type uK'}
variable [Fintype A] [DecidableEq A]
variable [Fintype B] [DecidableEq B]
variable [Fintype K]

/-- Monotonicity of the pointwise full-diamond error bound. -/
theorem fullDiamondErrorAtMost_mono
    {K₁ K₂ : Type*} [Fintype K₁] [Fintype K₂]
    {n m : ℕ}
    {Phi : FiniteKrausChannel K₁ (Fin n) (Fin m)}
    {Psi : FiniteKrausChannel K₂ (Fin n) (Fin m)}
    {epsilon delta : ℝ}
    (h : FiniteKrausChannel.FullDiamondErrorAtMost Phi Psi epsilon)
    (hle : epsilon ≤ delta) :
    FiniteKrausChannel.FullDiamondErrorAtMost Phi Psi delta := by
  exact ⟨fun rho ↦ (h.1 rho).trans hle,
    fun referenceDim href rho ↦
      (h.2 referenceDim href rho).trans hle⟩

/-- The finite-dimensional identity-target information-disturbance theorem
with the exact output orientation and full-diamond normalization used by the
paper. -/
theorem kswSchrodingerDiamond_lt_one
    {a b : ℕ} (eA : A ≃ Fin a) (eB : B ≃ Fin b)
    (V : Matrix (B × A) (Fin 2) ℂ) (hV : Vᴴ * V = 1)
    (D : FiniteKrausChannel K (Fin a) (Fin 2))
    (epsilon : ℝ) (hepsilon : 0 ≤ epsilon) (hepsilonOne : epsilon < 1)
    (hcorrect : FiniteKrausChannel.FullDiamondErrorAtMost
      (D.comp ((FiniteKrausChannel.reindex eA).comp
        ((FiniteKrausChannel.discardFirst B A).comp
          (FiniteKrausChannel.ofIsometry V hV))))
      (FiniteKrausChannel.identity :
        FiniteKrausChannel (Fin 1) (Fin 2) (Fin 2)) epsilon) :
    ∃ zeta : DensityMatrix b,
      FiniteKrausChannel.FullDiamondErrorAtMost
        ((FiniteKrausChannel.reindex eB).comp
          ((FiniteKrausChannel.discardSecond B A).comp
            (FiniteKrausChannel.ofIsometry V hV)))
        (FiniteKrausChannel.constant (n := 2) zeta)
        (2 * Real.sqrt epsilon) := by
  classical
  let W := recoveredIsometry eA V D
  have hW : Wᴴ * W = 1 := recoveredIsometry_conjTranspose_mul eA V hV D
  let retained :=
    (FiniteKrausChannel.discardSecond (Fin 2) (B × K)).comp
      (FiniteKrausChannel.ofIsometry W hW)
  have hretained : FiniteKrausChannel.FullDiamondErrorAtMost retained
      (FiniteKrausChannel.identity :
        FiniteKrausChannel (Fin 1) (Fin 2) (Fin 2)) epsilon := by
    exact FiniteKrausChannel.fullDiamondErrorAtMost_congr_action
      (D.comp ((FiniteKrausChannel.reindex eA).comp
        ((FiniteKrausChannel.discardFirst B A).comp
          (FiniteKrausChannel.ofIsometry V hV)))) retained
      (FiniteKrausChannel.identity :
        FiniteKrausChannel (Fin 1) (Fin 2) (Fin 2))
      (FiniteKrausChannel.identity :
        FiniteKrausChannel (Fin 1) (Fin 2) (Fin 2))
      (fun X ↦ discardEnvironment_recoveredDilationChannel_action
        eA V hV D X)
      (fun _ ↦ rfl) hcorrect
  obtain ⟨eta, heta, hclose⟩ :=
    exists_unit_environment_close W hW epsilon hepsilon hepsilonOne
      hretained
  let J := identityEnvironmentIsometry eta
  have hJ : Jᴴ * J = 1 :=
    identityEnvironmentIsometry_conjTranspose_mul eta heta
  let C : FiniteKrausChannel ((Fin 2 × K) × Fin 1)
      (Fin 2 × (B × K)) (Fin b) :=
    (FiniteKrausChannel.reindex eB).comp
      ((FiniteKrausChannel.discardSecond B K).comp
        (FiniteKrausChannel.discardFirst (Fin 2) (B × K)))
  have hpostSmall :=
    FiniteKrausChannel.fullDiamondErrorAtMost_postcomp_ofIsometries
      C W J hW hJ
  have hpost := fullDiamondErrorAtMost_mono hpostSmall
    (mul_le_mul_of_nonneg_left hclose (by norm_num))
  let PhiJ := (FiniteKrausChannel.discardFirst (Fin 2) (B × K)).comp
    (FiniteKrausChannel.ofIsometry J hJ)
  let CBK : FiniteKrausChannel (K × Fin 1) (B × K) (Fin b) :=
    (FiniteKrausChannel.reindex eB).comp
      (FiniteKrausChannel.discardSecond B K)
  have hPhiJ : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      PhiJ.action X = X.trace • environmentPureMatrix eta := by
    intro X
    exact discardQubit_identityDilationChannel_action eta heta X
  obtain ⟨zeta, hzeta⟩ :=
    FiniteKrausChannel.exists_constant_of_action_trace_prepare CBK PhiJ
      (environmentPureMatrix eta) hPhiJ
  refine ⟨zeta, ?_⟩
  exact FiniteKrausChannel.fullDiamondErrorAtMost_congr_action
    (C.comp (FiniteKrausChannel.ofIsometry W hW))
    ((FiniteKrausChannel.reindex eB).comp
      ((FiniteKrausChannel.discardSecond B A).comp
        (FiniteKrausChannel.ofIsometry V hV)))
    (C.comp (FiniteKrausChannel.ofIsometry J hJ))
    (FiniteKrausChannel.constant (n := 2) zeta)
    (fun X ↦ by
      simp only [C, FiniteKrausChannel.comp_action]
      apply congrArg (FiniteKrausChannel.reindex eB).action
      simpa only [W, recoveredDilationChannel,
        FiniteKrausChannel.comp_action] using
        (discardRecovery_recoveredDilationChannel_action
          eA V hV D X).symm)
    (fun X ↦ by
      simpa only [C, CBK, PhiJ, FiniteKrausChannel.comp_action] using
        (hzeta X).symm)
    hpost

/-- For error at least one, the universal full-diamond bound `2` is already
strong enough for the KSW conclusion. -/
theorem kswSchrodingerDiamond_one_le
    {b : ℕ} (eB : B ≃ Fin b)
    (V : Matrix (B × A) (Fin 2) ℂ) (hV : Vᴴ * V = 1)
    (epsilon : ℝ) (hepsilonOne : 1 ≤ epsilon) :
    ∃ zeta : DensityMatrix b,
      FiniteKrausChannel.FullDiamondErrorAtMost
        ((FiniteKrausChannel.reindex eB).comp
          ((FiniteKrausChannel.discardSecond B A).comp
            (FiniteKrausChannel.ofIsometry V hV)))
        (FiniteKrausChannel.constant (n := 2) zeta)
        (2 * Real.sqrt epsilon) := by
  let Bob := (FiniteKrausChannel.reindex eB).comp
    ((FiniteKrausChannel.discardSecond B A).comp
      (FiniteKrausChannel.ofIsometry V hV))
  let zeta : DensityMatrix b := Bob.mapDensity qubitZeroDensity
  refine ⟨zeta, ?_⟩
  apply fullDiamondErrorAtMost_mono
    (FiniteKrausChannel.fullDiamondErrorAtMost_two Bob
      (FiniteKrausChannel.constant (n := 2) zeta))
  have hsqrt : 1 ≤ Real.sqrt epsilon := by
    exact Real.one_le_sqrt.mpr hepsilonOne
  linarith

end InformationDisturbanceConclusion

end KswInformationDisturbance

/-- Kernel-checked finite-dimensional KSW information-disturbance theorem
at the exact interface consumed by the routing proof. -/
theorem kswSchrodingerDiamond : KswSchrodingerDiamondHypothesis := by
  intro A B _ _ _ _ a b eA eB V hV K _ D epsilon hepsilon hcorrect
  by_cases hepsilonOne : epsilon < 1
  · exact KswInformationDisturbance.kswSchrodingerDiamond_lt_one
      eA eB V hV D epsilon hepsilon hepsilonOne hcorrect
  · exact KswInformationDisturbance.kswSchrodingerDiamond_one_le
      eB V hV epsilon (le_of_not_gt hepsilonOne)

end FRouting
