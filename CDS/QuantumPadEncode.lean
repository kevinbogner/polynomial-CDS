module

public import CDS.QuantumPad

@[expose] public section

namespace CDS.Quantum.Pad

open Matrix
open scoped BigOperators ComplexOrder Kronecker

noncomputable section

variable {T A B : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

section KeyMixture

variable {I J O P : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [Fintype P] [DecidableEq P]

omit [DecidableEq O] [DecidableEq P] in
theorem left_ofKraus {K : Type} [Fintype K] (V : K → Matrix O I ℂ)
    (hV : ∑ k, (V k)ᴴ * V k = 1) (D : Channel J P) (M : Operator (I × J)) :
    (ofKraus V hV).both D M = ∑ k, ∑ j : Fin D.krausCount,
      (V k ⊗ₖ D.kraus j) * M * (V k ⊗ₖ D.kraus j)ᴴ :=
  (Fintype.equivFin K).symm.sum_comp (fun k => ∑ j : Fin D.krausCount,
    (V k ⊗ₖ D.kraus j) * M * (V k ⊗ₖ D.kraus j)ᴴ)

/-- Alice draws a uniform two-bit key using local randomness in a CPTP channel. -/
def mixChannels (C : Key → Channel I O) : Channel I O :=
  ofKraus (fun u : Σ k, Fin (C k).krausCount => (2 : ℂ)⁻¹ • (C u.1).kraus u.2) (by
    simp only [Fintype.sum_sigma, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← Finset.smul_sum, Channel.complete]
    norm_num [Key, Fintype.sum_prod_type, Fintype.sum_bool, ← add_smul]
    ext i j
    by_cases h : i = j <;> simp [Matrix.smul_apply, Matrix.ofNat_apply, Matrix.one_apply, h])

omit [DecidableEq O] [DecidableEq P] in
theorem mix_both (C : Key → Channel I O) (D : Channel J P) (M : Operator (I × J)) :
    (mixChannels C).both D M = ∑ k : Key, (4 : ℂ)⁻¹ • (C k).both D M := by
  rw [mixChannels, left_ofKraus, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Channel.both, Matrix.smul_kronecker, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Finset.smul_sum]
  norm_num

end KeyMixture

/-- A uniformly random classical tape, copied to both senders. -/
def tapeState (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] : Density (T × T) where
  matrix := Matrix.diagonal fun t => if t.1 = t.2 then (Fintype.card T : ℂ)⁻¹ else 0
  positive := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    split_ifs
    · change 0 ≤ (↑((Fintype.card T : ℝ)) : ℂ)⁻¹
      rw [← Complex.ofReal_inv]
      exact Complex.zero_le_real.mpr (by positivity)
    · exact le_rfl
  trace_one := by
    classical
    simp [Fintype.sum_prod_type, Matrix.trace_diagonal, Fintype.card_ne_zero]

/-- Alice reads her tape, encrypts the qubit and sends a classical label.
Her label can include the messages for both key bits. -/
def sendKraus (key : T → Key) (label : T → A) (t : T) : Matrix (Qubit × A) (Qubit × T) ℂ :=
  fun i j => if j.2 = t ∧ i.2 = label t then pauli (key t) i.1 j.1 else 0

def classicalKraus (label : T → B) (t : T) : Matrix B T ℂ :=
  Matrix.single (label t) t 1

omit [Nonempty T] in
theorem send_complete (key : T → Key) (label : T → A) :
    ∑ t, (sendKraus key label t)ᴴ * sendKraus key label t = 1 := by
  ext ⟨i,t⟩ ⟨j,u⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, sendKraus]
  by_cases e : t = u
  · subst u
    rw [Finset.sum_eq_single t]
    · simpa [Fintype.sum_prod_type, apply_ite, mul_ite, ite_mul, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrFun (congrFun (pauli_adjoint_mul (key t)) i) j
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

omit [Nonempty T] in
theorem classical_complete (label : T → B) :
    ∑ t, (classicalKraus label t)ᴴ * classicalKraus label t = 1 := by
  simp [classicalKraus, Matrix.sum_single_one]

def sendChannel (key : T → Key) (label : T → A) : Channel (Qubit × T) (Qubit × A) :=
  ofKraus (sendKraus key label) (send_complete key label)

def classicalChannel (label : T → B) : Channel T B :=
  ofKraus (classicalKraus label) (classical_complete label)

theorem both_tensor {I J O P : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype O] [Fintype P] (C : Channel I O) (D : Channel J P)
    (M : Operator I) (N : Operator J) :
    C.both D (M ⊗ₖ N) = C.action M ⊗ₖ D.action N := by
  simp only [Channel.both, Channel.action, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]
  ext ⟨i,j⟩ ⟨i',j'⟩
  simp [Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem both_sum {I J O P L : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] [Fintype O] [Fintype P] [Fintype L]
    (C : Channel I O) (D : Channel J P) (M : L → Operator (I × J)) :
    C.both D (∑ l, M l) = ∑ l, C.both D (M l) := by
  simp only [Channel.both, Matrix.mul_sum, Matrix.sum_mul]
  let w := fun k b l => (C.kraus k ⊗ₖ D.kraus b) * M l * (C.kraus k ⊗ₖ D.kraus b)ᴴ
  change (∑ k, ∑ b, ∑ l, w k b l) = ∑ l, ∑ k, ∑ b, w k b l
  calc
    _ = ∑ k, ∑ l, ∑ b, w k b l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem both_smul {I J O P : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] [Fintype O] [Fintype P]
    (C : Channel I O) (D : Channel J P) (z : ℂ) (M : Operator (I × J)) :
    C.both D (z • M) = z • C.both D M := by
  simp [Channel.both, Finset.smul_sum]

def basisProjector {I : Type} [DecidableEq I] (i : I) : Operator I := Matrix.single i i 1

omit [Nonempty T] [Fintype B] in
theorem classical_branch (label : T → B) (l t : T) :
    classicalKraus label l * basisProjector t * (classicalKraus label l)ᴴ =
      if l = t then basisProjector (label t) else 0 := by
  by_cases e : l = t
  · subst l
    simp [classicalKraus, basisProjector]
  · simp [classicalKraus, basisProjector, e]

omit [Nonempty T] in
theorem classical_projector (label : T → B) (t : T) :
    (classicalChannel label).action (basisProjector t) = basisProjector (label t) := by
  rw [classicalChannel, ofKraus_action]
  simp [classical_branch]

omit [Fintype T] [Nonempty T] [Fintype A] in
theorem send_tensor (key : T → Key) (label : T → A) (l : T) :
    sendKraus key label l = pauli (key l) ⊗ₖ classicalKraus label l := by
  ext ⟨i,a⟩ ⟨j,t⟩
  by_cases ht : t = l <;> by_cases ha : a = label l <;>
    simp [sendKraus, classicalKraus, ht, ha, Ne.symm]

omit [Nonempty T] in
theorem send_projector (key : T → Key) (label : T → A) (M : Operator Qubit) (t : T) :
    (sendChannel key label).action (M ⊗ₖ basisProjector t) =
      cipher (key t) M ⊗ₖ basisProjector (label t) := by
  rw [sendChannel, ofKraus_action]
  simp only [send_tensor, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    classical_branch]
  rw [Finset.sum_eq_single t]
  · simp [cipher]
  · intro l _ hl
    simp [hl]
  · simp

/-- Product of an arbitrary input operator and the initially shared tape state,
with registers grouped according to the sender that holds them. -/
def start (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (M : Operator Qubit) :
    Operator ((Qubit × T) × T) :=
  fun i j => M i.1.1 j.1.1 * (tapeState T).matrix (i.1.2,i.2) (j.1.2,j.2)

theorem start_sum (M : Operator Qubit) :
    start T M = ∑ t : T, (Fintype.card T : ℂ)⁻¹ •
      ((M ⊗ₖ basisProjector t) ⊗ₖ basisProjector t) := by
  ext ⟨⟨i,s⟩,s'⟩ ⟨⟨j,u⟩,u'⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single s]
  · classical
    by_cases h : s = s' <;> by_cases hu : s = u <;> by_cases hv : s = u' <;>
      simp_all [start, tapeState, basisProjector, Matrix.diagonal_apply,
        Matrix.smul_apply, Prod.ext_iff, mul_comm, eq_comm]
  · intro l _ hl
    simp [basisProjector, Matrix.single_apply, Matrix.smul_apply, hl]
  · simp

/-- The two simultaneous local encoders produce the average over the shared
tape of a Pauli ciphertext and both classical message labels. -/
theorem encode (key : T → Key) (alice : T → A) (bob : T → B) (M : Operator Qubit) :
    (sendChannel key alice).both (classicalChannel bob) (start T M) =
      ∑ t, (Fintype.card T : ℂ)⁻¹ •
        ((cipher (key t) M ⊗ₖ basisProjector (alice t)) ⊗ₖ basisProjector (bob t)) := by
  rw [start_sum, both_sum]
  simp only [both_smul, both_tensor, send_projector, classical_projector]

end
end CDS.Quantum.Pad
