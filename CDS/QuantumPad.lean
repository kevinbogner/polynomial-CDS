module

public import Statement

@[expose] public section

namespace CDS.Quantum.Pad

open Matrix
open scoped BigOperators ComplexOrder Kronecker

noncomputable section

theorem pauli_mul_adjoint (key : Key) : pauli key * (pauli key)ᴴ = 1 := by
  rcases key with ⟨a,b⟩
  ext i j
  cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, pauli]

theorem pauli_adjoint_mul (key : Key) : (pauli key)ᴴ * pauli key = 1 :=
  mul_eq_one_comm.mp (pauli_mul_adjoint key)

def decipher (key : Key) (M : Operator Qubit) : Operator Qubit :=
  (pauli key)ᴴ * M * pauli key

@[simp] theorem decipher_cipher (key : Key) (M : Operator Qubit) :
    decipher key (cipher key M) = M := by
  simp only [decipher, cipher, Matrix.mul_assoc, pauli_adjoint_mul, Matrix.mul_one]
  rw [← Matrix.mul_assoc, pauli_adjoint_mul, Matrix.one_mul]

theorem twirl (M : Operator Qubit) :
    (∑ k : Key, (4 : ℂ)⁻¹ • cipher k M) = M.trace • ((2 : ℂ)⁻¹ • 1) := by
  ext q r
  fin_cases q <;> fin_cases r <;>
    norm_num [cipher, pauli, Matrix.trace, Matrix.diag_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool] <;> ring

/-- Product of the maximally mixed qubit with the classical law `w`. -/
def mixedWithTranscript {T : Type} [Fintype T] [DecidableEq T] (w : T → ℂ)
    (hw : ∀ t, 0 ≤ w t) (total : ∑ t, w t = 1) : Density (Qubit × T) where
  matrix := Matrix.diagonal fun i => (2 : ℂ)⁻¹ * w i.2
  positive := Matrix.posSemidef_diagonal_iff.mpr fun i => by
    have hr : (0 : ℂ) ≤ (2 : ℂ)⁻¹ := by
      simpa only [Complex.ofReal_inv, Complex.ofReal_ofNat] using
        (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹))
    exact mul_nonneg hr (hw i.2)
  trace_one := by
    rw [Matrix.trace_diagonal, Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, total, mul_one]
    norm_num [Fin.sum_univ_two]

/-- A ciphertext accompanied by a classical transcript represented in its
computational basis. `likelihood k t` is the conditional probability of `t`
given the key `k`. -/
def ciphertext {T : Type} [DecidableEq T] (likelihood : Key → T → ℂ) (M : Operator Qubit) :
    Operator (Qubit × T) :=
  fun i j => if i.2 = j.2 then
    ∑ k : Key, (4 : ℂ)⁻¹ * likelihood k i.2 * cipher k M i.1 j.1 else 0

/-- If the complete transcript distribution is independent of the key, the
ciphertext channel is a replacement channel, on every input operator. -/
theorem ciphertext_private {T : Type} [DecidableEq T] (likelihood : Key → T → ℂ)
    (h : ∀ k t, likelihood k t = likelihood (false,false) t) (M : Operator Qubit) :
    ciphertext likelihood M = M.trace • ciphertext likelihood (Matrix.single 0 0 1) := by
  ext ⟨i,t⟩ ⟨j,t'⟩
  by_cases e : t = t'
  · subst t'
    have htw (X : Operator Qubit) :
        (∑ k : Key, (4 : ℂ)⁻¹ * likelihood k t * cipher k X i j) =
          likelihood (false,false) t * (X.trace * ((2 : ℂ)⁻¹ * (1 : Operator Qubit) i j)) := by
      have ht := congrFun (congrFun (twirl X) i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at ht
      rw [← ht, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [h k t]
      ring
    simp only [ciphertext, ite_true, Matrix.smul_apply, smul_eq_mul, htw,
      Matrix.trace_single_eq_same, one_mul]
    ring
  · simp [ciphertext, e]

theorem ciphertext_replacement {T : Type} [Fintype T] [DecidableEq T]
    (likelihood : Key → T → ℂ) (w : T → ℂ) (h : ∀ k t, likelihood k t = w t)
    (hw : ∀ t, 0 ≤ w t) (total : ∑ t, w t = 1) :
    ciphertext likelihood = replace (mixedWithTranscript w hw total) := by
  funext M
  ext ⟨i,t⟩ ⟨j,t'⟩
  by_cases e : t = t'
  · subst t'
    have htw := congrFun (congrFun (twirl M) i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at htw
    unfold ciphertext replace mixedWithTranscript
    simp only [ite_true, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, h]
    rw [show (∑ k : Key, 4⁻¹ * w t * cipher k M i j) =
        w t * (∑ k : Key, 4⁻¹ * cipher k M i j) by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring, htw]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply, mul_comm, mul_assoc]
  · simp [ciphertext, replace, mixedWithTranscript, e]

/-- Kraus families indexed by any finite type give channels on the physical
registers of the statement. -/
def ofKraus {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [Fintype K]
    (V : K → Matrix O I ℂ) (hV : ∑ k, (V k)ᴴ * V k = 1) : Channel I O where
  krausCount := Fintype.card K
  kraus k := V ((Fintype.equivFin K).symm k)
  complete := ((Fintype.equivFin K).symm.sum_comp (fun k => (V k)ᴴ * V k)).trans hV

theorem ofKraus_action {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [Fintype K]
    (V : K → Matrix O I ℂ) (hV : ∑ k, (V k)ᴴ * V k = 1) (M : Operator I) :
    (ofKraus V hV).action M = ∑ k, V k * M * (V k)ᴴ :=
  (Fintype.equivFin K).symm.sum_comp (fun k => V k * M * (V k)ᴴ)

/-- Read a classical flag in the computational basis and apply the Pauli
decryption prescribed by that flag. -/
def readKraus {T : Type} [DecidableEq T] (guess : T → Key) (t : T) :
    Matrix Qubit (Qubit × T) ℂ :=
  fun i j => if j.2 = t then (pauli (guess t))ᴴ i j.1 else 0

theorem read_complete {T : Type} [Fintype T] [DecidableEq T] (guess : T → Key) :
    ∑ t, (readKraus guess t)ᴴ * readKraus guess t = 1 := by
  ext ⟨i,t⟩ ⟨j,u⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, readKraus]
  by_cases e : t = u
  · subst u
    rw [Finset.sum_eq_single t]
    · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun (pauli_mul_adjoint (guess t)) i) j
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  · have hd : (i,t) ≠ (j,u) := fun h => e (congrArg Prod.snd h)
    rw [Matrix.one_apply_ne hd]
    apply Finset.sum_eq_zero
    intro l _
    by_cases h : t = l
    · subst l
      simp [Ne.symm e]
    · simp [h]

def readChannel {T : Type} [Fintype T] [DecidableEq T] (guess : T → Key) :
    Channel (Qubit × T) Qubit :=
  ofKraus (readKraus guess) (read_complete guess)

theorem read_action {T : Type} [Fintype T] [DecidableEq T] (guess : T → Key)
    (M : Operator (Qubit × T)) :
    (readChannel guess).action M =
      ∑ t, decipher (guess t) (fun i j => M (i,t) (j,t)) := by
  rw [readChannel, ofKraus_action]
  apply Finset.sum_congr rfl
  intro t _
  ext i j
  simp [readKraus, decipher, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, apply_ite, ite_mul, Finset.sum_ite_eq']
  have he (v : Qubit) : ((pauli (guess t))ᴴ *
      (show Operator Qubit from fun a b => M (a,t) (b,t))) i v =
        ∑ a, (pauli (guess t))ᴴ i a * M (a,t) (v,t) := Matrix.mul_apply
  rw [he 0, he 1]
  simp [Fin.sum_univ_two, Matrix.conjTranspose_apply]

theorem read_ciphertext {T : Type} [Fintype T] [DecidableEq T] (guess : T → Key)
    (likelihood : Key → T → ℂ) (total : ∀ k, ∑ t, likelihood k t = 1)
    (correct : ∀ k t, likelihood k t ≠ 0 → guess t = k) (M : Operator Qubit) :
    (readChannel guess).action (ciphertext likelihood M) = M := by
  rw [read_action]
  have block (t : T) : (fun i j => ciphertext likelihood M (i,t) (j,t)) =
      ∑ k, ((4 : ℂ)⁻¹ * likelihood k t) • cipher k M := by
    ext i j
    simp [ciphertext, Matrix.sum_apply, Matrix.smul_apply]
  simp_rw [block]
  have dec (k' : Key) (t : T) :
      decipher k' (∑ k, ((4 : ℂ)⁻¹ * likelihood k t) • cipher k M) =
      ∑ k, ((4 : ℂ)⁻¹ * likelihood k t) • decipher k' (cipher k M) := by
    simp [decipher, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [dec]
  rw [Finset.sum_comm]
  have term (k : Key) (t : T) : ((4 : ℂ)⁻¹ * likelihood k t) •
      decipher (guess t) (cipher k M) = ((4 : ℂ)⁻¹ * likelihood k t) • M := by
    by_cases h : likelihood k t = 0
    · simp [h]
    · simp [correct k t h]
  simp only [term, ← Finset.sum_smul, ← Finset.mul_sum, total, mul_one]
  ext i j
  simp [Matrix.smul_apply, Fintype.card_prod]

end
end CDS.Quantum.Pad
