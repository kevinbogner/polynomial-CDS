import CDS.QuantumTeleport
import CDS.QuantumRepair
import CDS.QuantumPad

/-! The public classical transcript of a hidden-guess repair. For any pair
of Bell outcomes, the shared swap and Pauli masks permute the transcripts.
The selected bank is the only quantum output. Its remaining Pauli is
determined entirely by the public transcript. -/

namespace CDS.Quantum.Hidden
open Matrix Teleport FRouting.ExactPhase
open scoped BigOperators Classical
noncomputable section

def padXor (a b : Bool × Bool) : Bool × Bool :=
  (Bool.xor a.1 b.1, Bool.xor a.2 b.2)

private def padSign (a b : Bool × Bool) : ℂ :=
  if a.2 && b.1 then -1 else 1

private theorem pauli_pad_mul (a b : Bool × Bool) :
    pauli a * pauli b = padSign a b • pauli (padXor a b) := by
  rcases a with ⟨x,z⟩
  rcases b with ⟨x',z'⟩
  ext i j
  cases x <;> cases z <;> cases x' <;> cases z' <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauli, padSign, padXor, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two]

private theorem padSign_norm (a b : Bool × Bool) : star (padSign a b) * padSign a b = 1 := by
  unfold padSign
  split_ifs <;> norm_num

def xorBellKeys {α : Type} (a b : BellKey α) : BellKey α :=
  fun i => padXor (a i) (b i)

theorem xorBellKeys_comm {α : Type} (a b : BellKey α) : xorBellKeys a b = xorBellKeys b a := by
  funext i
  simp [xorBellKeys,padXor,Bool.xor_comm]

private theorem padXor_twice (a b : Bool × Bool) : padXor a (padXor a b) = b := by
  rcases a with ⟨x,z⟩
  rcases b with ⟨x',z'⟩
  cases x <;> cases z <;> cases x' <;> cases z' <;> rfl

def bellMaskEquiv {α : Type} (a : BellKey α) : BellKey α ≃ BellKey α where
  toFun := xorBellKeys a
  invFun := xorBellKeys a
  left_inv b := funext fun i => padXor_twice (a i) (b i)
  right_inv b := funext fun i => padXor_twice (a i) (b i)

def tensorPadSign {α : Type} [Fintype α] (a b : BellKey α) : ℂ :=
  ∏ i, padSign (a i) (b i)

theorem tensorPadSign_norm {α : Type} [Fintype α] (a b : BellKey α) :
    star (tensorPadSign a b) * tensorPadSign a b = 1 := by
  simp only [tensorPadSign, star_prod, ← Finset.prod_mul_distrib, padSign_norm,
    Finset.prod_const_one]

theorem tensorPauli_pad_mul {α : Type} [Fintype α] [DecidableEq α] (a b : BellKey α) :
    tensorPauli a * tensorPauli b = tensorPadSign a b • tensorPauli (xorBellKeys a b) := by
  ext i j
  simp only [Matrix.mul_apply, tensorPauli, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun t (k : Fin 2) => pauli (a t) (i t) k * pauli (b t) k (j t))]
  conv_lhs => arg 2; ext t; change (pauli (a t) * pauli (b t)) (i t) (j t)
  simp only [pauli_pad_mul, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    tensorPadSign]
  rfl

theorem tensorPauli_unmask {α : Type} [Fintype α] [DecidableEq α] (raw pad : BellKey α) :
    (tensorPauli (xorBellKeys raw pad))ᴴ * tensorPauli pad * tensorPauli raw =
      tensorPadSign pad raw • (1 : Matrix (Qubits α) (Qubits α) ℂ) := by
  rw [Matrix.mul_assoc, tensorPauli_pad_mul, xorBellKeys_comm pad raw, Matrix.mul_smul,
    tensorPauli_isometry]


/-- Alice sends a pair of masked Bell outcomes. Bob sends the selected
position together with the selected, padded quantum bank. -/
abbrev Label (α : Type) := (BellKey α × BellKey α) × Bool
abbrev Seed (α : Type) := Bool × BellKey α × BellKey α

def announce {α : Type} (hit : Bool) (a b : BellKey α) (s : Seed α) : Label α :=
  let keys := (xorBellKeys a s.2.1, xorBellKeys b s.2.2)
  ((if s.1 then keys.swap else keys), s.1 ^^ hit)

def reverseSeed {α : Type} (hit : Bool) (a b : BellKey α) (v : Label α) : Seed α :=
  let w := v.2 ^^ hit
  let keys := if w then v.1.swap else v.1
  (w, xorBellKeys a keys.1, xorBellKeys b keys.2)

/-- Even conditioned on the Bell outcomes and the success of the guess,
each transcript has precisely one compatible triple of masks and swap. -/
def labelsEquiv {α : Type} (hit : Bool) (a b : BellKey α) : Seed α ≃ Label α where
  toFun := announce hit a b
  invFun := reverseSeed hit a b
  left_inv := by
    rintro ⟨w,p,q⟩
    have H (a p : BellKey α) : xorBellKeys a (xorBellKeys a p) = p :=
      (bellMaskEquiv a).left_inv p
    cases w <;> cases hit <;> simp [announce, reverseSeed, H]
  right_inv := by
    rintro ⟨⟨p,q⟩,j⟩
    have H (a p : BellKey α) : xorBellKeys a (xorBellKeys a p) = p :=
      (bellMaskEquiv a).left_inv p
    cases j <;> cases hit <;> simp [announce, reverseSeed, H]

variable {α : Type} [Fintype α] [DecidableEq α]

def selectedKey (v : Label α) : BellKey α := if v.2 then v.1.2 else v.1.1

def mask (p : BellKey α) (X : Operator (Qubits α)) := tensorPauli p * X * (tensorPauli p)ᴴ

theorem mask_mask (a b : BellKey α) (X : Operator (Qubits α)) :
    mask a (mask b X) = mask (xorBellKeys a b) X := by
  have H := tensorPauli_pad_mul a b
  have norm := tensorPadSign_norm a b
  change _ = tensorPauli _ * X * (tensorPauli _)ᴴ
  calc _ = (tensorPauli a * tensorPauli b) * X * (tensorPauli a * tensorPauli b)ᴴ := by
             simp only [mask, Matrix.conjTranspose_mul, Matrix.mul_assoc]
       _ = _ := by
             rw [H, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
               norm, one_smul]

theorem selected_mask (hit : Bool) (a b : BellKey α) (s : Seed α)
    (X Y : Operator (Qubits α)) :
    (if hit then mask s.2.2 (mask b Y) else mask s.2.1 (mask a X)) =
      mask (selectedKey (announce hit a b s)) (if hit then Y else X) := by
  rcases s with ⟨w,p,q⟩
  cases w <;> cases hit <;> simp [selectedKey, announce, mask_mask, xorBellKeys_comm a p,
    xorBellKeys_comm b q]

/-- At every transcript the entire remaining quantum register is the
selected matrix conjugated by the announced key. The equality sums over
all shared masks, including the unreleased one. -/
theorem branch_block (hit : Bool) (a b : BellKey α) (v : Label α)
    (X Y : Operator (Qubits α)) :
    (∑ s : Seed α, if announce hit a b s = v then
      (if hit then mask s.2.2 (mask b Y) else mask s.2.1 (mask a X)) else 0) =
      mask (selectedKey v) (if hit then Y else X) := by
  classical
  simp_rw [selected_mask]
  change (∑ s : Seed α, (fun u : Label α => if u = v then
      mask (selectedKey u) (if hit then Y else X) else 0) (labelsEquiv hit a b s)) = _
  rw [(labelsEquiv hit a b).sum_comp (fun u : Label α => if u = v then
      mask (selectedKey u) (if hit then Y else X) else 0)]
  simp

/-- Summing over guesses leaves the original state on all misses and the
replacement on the single hit, including the case of one possible guess. -/
theorem sum_guess {G M : Type} [Fintype G] [DecidableEq G] [AddCommMonoid M]
    (y : G) (X : M) (Y : G → M) :
    (∑ g : G, if g = y then Y g else X) = (Fintype.card G - 1) • X + Y y := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ y)]
  simp only [ite_true]
  have h : (∑ g ∈ Finset.univ.erase y, if g = y then Y g else X) =
      ∑ _g ∈ Finset.univ.erase y, X := by
    apply Finset.sum_congr rfl
    intro g hg
    rw [ite_eq_right (Finset.mem_erase.mp hg).1]
  rw [h, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- Embed a quantum bank into the orthogonal block for a public label. -/
def embed (v : Label α) : Matrix (Label α × Qubits α) (Qubits α) ℂ :=
  fun i j => if i.1 = v then (1 : Operator (Qubits α)) i.2 j else 0

theorem embed_adjoint (u v : Label α) :
    (embed u)ᴴ * embed v = if u = v then 1 else 0 := by
  ext i j
  by_cases h : u = v
  · subst v
    simp [embed, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Matrix.one_apply, mul_ite, eq_comm]
  · simp [embed, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Matrix.one_apply, mul_ite, h, Ne.symm h]

theorem embed_complete : ∑ v : Label α, embed v * (embed v)ᴴ = 1 := by
  ext ⟨v,i⟩ ⟨w,j⟩
  by_cases hv : v = w <;> by_cases hi : i = j <;>
    simp [hv, hi, embed, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Matrix.sum_apply, ite_mul, eq_comm, Ne.symm]

def writeK (v : Label α) : Matrix (Label α × Qubits α) (Qubits α) ℂ := embed v * tensorPauli (selectedKey v)

/-- Discard the public label after applying its inverse Pauli. -/
def read : Channel (Label α × Qubits α) (Qubits α) :=
  Pad.ofKraus (fun v => (writeK v)ᴴ) (by
    simp only [writeK, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul]
    convert embed_complete using 1
    apply Finset.sum_congr rfl
    intro v _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (tensorPauli _),
      mul_eq_one_comm.mp (tensorPauli_isometry _), Matrix.one_mul])

def pack (X : Operator (Qubits α)) : Operator (Label α × Qubits α) :=
  (Fintype.card (Label α) : ℂ)⁻¹ • ∑ v : Label α, writeK v * X * (writeK v)ᴴ

private theorem read_write (u v : Label α) : (writeK u)ᴴ * writeK v =
    if u = v then 1 else 0 := by
  unfold writeK
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (embed u)ᴴ, embed_adjoint]
  by_cases h : u = v
  · subst v; simp [tensorPauli_isometry]
  · simp [h]

theorem read_pack (X : Operator (Qubits α)) : read.action (pack X) = X := by
  classical
  rw [read, Pad.ofKraus_action]
  unfold pack
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.conjTranspose_conjTranspose, ← Finset.smul_sum]
  have H (u v : Label α) :
      (writeK u)ᴴ * (writeK v * X * (writeK v)ᴴ) * writeK u = if u = v then X else 0 := by
    simp only [← Matrix.mul_assoc]
    rw [read_write, Matrix.mul_assoc _ (writeK v)ᴴ, read_write]
    by_cases h : u = v <;> simp [h, Ne.symm]
  simp_rw [H]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

theorem pack_apply (X : Operator (Qubits α)) (v w : Label α) (i j : Qubits α) :
    pack X (v,i) (w,j) = if v = w then
      (Fintype.card (Label α) : ℂ)⁻¹ * mask (selectedKey v) X i j else 0 := by
  have E (t : Label α) : writeK t (v,i) = fun k => if v = t then tensorPauli (selectedKey t) i k else 0 := by
    funext k
    simp [writeK, embed, Matrix.mul_apply, Matrix.one_apply, ite_mul]
  have E' (t : Label α) : writeK t (w,j) = fun k => if w = t then tensorPauli (selectedKey t) j k else 0 := by
    funext k
    simp [writeK, embed, Matrix.mul_apply, Matrix.one_apply, ite_mul]
  simp only [pack, mask, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, E, E']
  by_cases h : v = w
  · subst w
    simp [ite_mul, apply_ite, Finset.sum_ite_irrel]
  · simp [h, ite_mul, apply_ite, Finset.sum_ite_irrel]


end
end CDS.Quantum.Hidden
