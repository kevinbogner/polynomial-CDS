import FRouting.ExactPhaseTeleportation
import FRouting.FiniteKrausCorrectnessTransport

/-! Bell teleportation of the message registers used by the hidden guess.
The tensor Bell measurement and its contraction are adapted from
`Research/BoundedRouting/Teleport.lean` in the routing project. -/

namespace CDS.Quantum.Teleport

open Matrix FRouting FRouting.ExactPhase FRouting.FiniteKrausChannel
open scoped BigOperators Kronecker

set_option maxSynthPendingDepth 30
set_option synthInstance.maxSize 4096

noncomputable section

abbrev Qubits (α : Type*) := α → Fin 2
abbrev BellKey (α : Type*) := α → Bool × Bool

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem qubits_card : Fintype.card (Qubits α) = 2 ^ Fintype.card α := by
  simp [Qubits]

theorem bellKey_card : Fintype.card (BellKey α) = 2 ^ (2 * Fintype.card α) := by
  simp [BellKey, pow_mul]

private theorem sum_product_pi {I : Type*} [Fintype I] (f : α → I → ℂ) :
    (∑ i : α → I, ∏ a, f a (i a)) = ∏ a, ∑ i, f a i := by
  rw [Fintype.prod_sum]

omit [DecidableEq α] in
private theorem product_delta {I : Type*} [DecidableEq I] [DecidableEq (α → I)] (q r : α → I) :
    (∏ i, if q i = r i then (1 : ℂ) else 0) = if q = r then 1 else 0 := by
  classical
  by_cases h : q = r
  · simp [h]
  · obtain ⟨i, hi⟩ : ∃ i, q i ≠ r i := by by_contra! hn; exact h (funext hn)
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]

/-- Computational-basis product of the single-qubit Bell transforms. -/
def tensorBell : Matrix (BellKey α) (Qubits α × Qubits α) ℂ :=
  fun k (q, t) => ∏ i, bell (k i) (q i, t i)

/-- Product of the single-qubit Pauli pads. -/
def tensorPauli (k : BellKey α) : Matrix (Qubits α) (Qubits α) ℂ :=
  fun c q => ∏ i, pauli (k i) (c i) (q i)

def tensorEPR (t c : Qubits α) : ℂ := ∏ i, eprAmplitude (t i) (c i)

theorem tensorBell_isometry :
    (tensorBell (α := α))ᴴ * (tensorBell (α := α)) = 1 := by
  classical
  ext ⟨q, t⟩ ⟨q', t'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorBell]
  simp_rw [← starRingEnd_apply, map_prod, starRingEnd_apply, ← Finset.prod_mul_distrib]
  rw [sum_product_pi (fun i k => star (bell k (q i, t i)) * bell k (q' i, t' i))]
  have h (i : α) : (∑ k, star (bell k (q i, t i)) * bell k (q' i, t' i)) =
      if q i = q' i ∧ t i = t' i then 1 else 0 := by
    have he := congrArg (fun A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ =>
      A (q i, t i) (q' i, t' i)) bell_conjTranspose_mul
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using he
  have ht (i : α) : (if q i = q' i ∧ t i = t' i then (1 : ℂ) else 0) =
      (if q i = q' i then 1 else 0) * (if t i = t' i then 1 else 0) := by
    by_cases hq : q i = q' i <;> by_cases ht : t i = t' i <;> simp [hq, ht]
  simp_rw [h, ht]
  rw [Finset.prod_mul_distrib, product_delta, product_delta]
  by_cases hq : q = q' <;> by_cases ht : t = t' <;> simp [Matrix.one_apply, hq, ht]

theorem tensorPauli_isometry (k : BellKey α) :
    (tensorPauli k)ᴴ * tensorPauli k = 1 := by
  classical
  ext q q'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorPauli]
  simp_rw [← starRingEnd_apply, map_prod, starRingEnd_apply, ← Finset.prod_mul_distrib]
  rw [sum_product_pi (fun i c => star (pauli (k i) c (q i)) * pauli (k i) c (q' i))]
  have h (i : α) : (∑ c, star (pauli (k i) c (q i)) * pauli (k i) c (q' i)) =
      if q i = q' i then 1 else 0 := by
    have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A (q i) (q' i))
      (pauli_conjTranspose_mul (k i))
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using he
  simp_rw [h]
  rw [product_delta, Matrix.one_apply]

def branchScale (α : Type*) [Fintype α] : ℂ := ((2 : ℂ)⁻¹) ^ Fintype.card α

theorem tensorBell_teleport_amplitude (k : BellKey α) (c q : Qubits α) :
    (∑ t, tensorBell k (q, t) * tensorEPR t c) = branchScale α * tensorPauli k c q := by
  simp only [tensorBell, tensorEPR, tensorPauli, ← Finset.prod_mul_distrib]
  rw [sum_product_pi (fun i t => bell (k i) (q i, t) * eprAmplitude t (c i))]
  simp_rw [bell_teleport_amplitude, Finset.prod_mul_distrib]
  simp [branchScale]

private theorem tensorEPR_norm :
    (∑ t : Qubits α, ∑ c : Qubits α, star (tensorEPR t c) * tensorEPR t c) = 1 := by
  have h (t : Fin 2) : (∑ c, star (eprAmplitude t c) * eprAmplitude t c) = (2 : ℂ)⁻¹ := by
    rw [Finset.sum_eq_single t]
    · simp [eprAmplitude]
    · intro c _ hc
      simp [eprAmplitude, Ne.symm hc]
    · simp
  have he (t : Qubits α) : (∑ c : Qubits α, star (tensorEPR t c) * tensorEPR t c) =
      ((2 : ℂ)⁻¹) ^ Fintype.card α := by
    simp only [tensorEPR]
    simp_rw [← starRingEnd_apply, map_prod, starRingEnd_apply, ← Finset.prod_mul_distrib]
    rw [sum_product_pi (fun i c => star (eprAmplitude (t i) c) * eprAmplitude (t i) c)]
    simp only [h, Finset.prod_const, Finset.card_univ]
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, qubits_card, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← mul_pow]
  norm_num

/-- Append the tensor of shared Bell pairs to the register being sent.
The preparation has no dependence on the input or classical labels. -/
def eprAppend : Matrix ((Qubits α × Qubits α) × Qubits α) (Qubits α) ℂ :=
  fun ((q, t), c) i => if q = i then tensorEPR t c else 0

theorem eprAppend_isometry :
    (eprAppend (α := α))ᴴ * (eprAppend (α := α)) = 1 := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, eprAppend, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · simpa only [h, ite_true, ite_eq_left rfl, Matrix.one_apply, starRingEnd_apply] using
        (tensorEPR_norm (α := α))
    · simp [h]
  · intro q _ hq
    simp [hq]
  · simp

private def bellMeasureKraus (k : BellKey α) :
    Matrix (BellKey α) (Qubits α × Qubits α) ℂ :=
  fun out input => if out = k then tensorBell k input else 0

omit [DecidableEq α] in
@[simp] private theorem bellMeasureKraus_apply (k out : BellKey α)
    (input : Qubits α × Qubits α) :
    bellMeasureKraus k out input = (if out = k then tensorBell k input else 0) := rfl

/-- Alice's local measurement instrument has a diagonal classical
outcome register. It touches only the outgoing qubits and local halves. -/
def bellMeasure :
    FiniteKrausChannel (BellKey α) (Qubits α × Qubits α) (BellKey α) where
  kraus := bellMeasureKraus
  completeness := by
    classical
    ext i j
    rw [← tensorBell_isometry (α := α)]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      bellMeasureKraus_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro out _
    rw [Finset.sum_eq_single out]
    · simp
    · intro k _ h
      simp [Ne.symm h]
    · simp

def prepare : FiniteKrausChannel (Fin 1) (Qubits α) ((Qubits α × Qubits α) × Qubits α) :=
  ofIsometry eprAppend eprAppend_isometry

/-- The key is the sole outgoing register. The second output factor
is the untouched remote half of the pre-shared pairs. -/
def beforeCorrection : FiniteKrausChannel (Fin 1 × (BellKey α × Fin 1))
    (Qubits α) (BellKey α × Qubits α) :=
  comp ((bellMeasure (α := α)).tensor
    (identity : FiniteKrausChannel (Fin 1) (Qubits α) (Qubits α))) prepare

theorem beforeCorrection_kraus (r : Fin 1) (key out : BellKey α) (s : Fin 1)
    (remote input : Qubits α) :
    (beforeCorrection (α := α)).kraus (r, key, s) (out, remote) input =
      if out = key then branchScale α * tensorPauli key remote input else 0 := by
  unfold beforeCorrection
  rw [comp_kraus, tensor_kraus]
  by_cases hk : out = key
  · subst out
    have h : ((bellMeasure (α := α)).kraus key ⊗ₖ
        (identity : FiniteKrausChannel (Fin 1) (Qubits α) (Qubits α)).kraus s *
        (prepare (α := α)).kraus r) (key, remote) input =
          ∑ t, tensorBell key (input, t) * tensorEPR t remote := by
      simp [Matrix.mul_apply, Matrix.one_apply, identity, prepare, ofIsometry,
        bellMeasure, eprAppend, Fintype.sum_prod_type, ite_mul, mul_ite]
    rw [h, tensorBell_teleport_amplitude, ite_eq_left rfl]
  · simp [Matrix.mul_apply, bellMeasure, hk]


end
end CDS.Quantum.Teleport
