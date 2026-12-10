import CDS.QuantumHiddenView
import CDS.QuantumLocal
import CDS.QuantumParallel
import CDS.QuantumComplementLocal

/-! The two candidate states for the hidden guess. The first is obtained
from the given bit protocol. Alice prepares the second locally from her
input, the guessed input, and the secret bit. -/

namespace CDS.Quantum.Hidden
open Matrix Teleport Local Parallel
open scoped BigOperators Kronecker Matrix.Norms.L2Operator MatrixOrder Classical ComplexOrder
noncomputable section

def wire (a : ℕ) : Qubits (Fin a) ≃ Register a := Fintype.equivOfCardEq (by simp [Qubits, Register])
def axes {α β : Type} : Qubits (α ⊕ β) ≃ (Qubits α × Qubits β) := Equiv.sumArrowEquivProdArrow _ _ _
def messageWire {n : ℕ} (p : BitProtocol n) : Qubits (Fin p.aliceMessage ⊕ Fin p.bobMessage) ≃ p.Messages :=
  axes.trans ((wire _).prodCongr (wire _))

def extendKey {α β : Type} (k : BellKey α) : BellKey (α ⊕ β) := Sum.elim k (fun _ => (false,false))

theorem pauli_extend {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (k : BellKey α) :
    tensorPauli (extendKey (β := β) k) = (tensorPauli k ⊗ₖ (1 : Operator (Qubits β))).submatrix axes axes := by
  ext i j
  have H (s t : Fin 2) : FRouting.ExactPhase.pauli (false,false) s t = (if s=t then 1 else 0) := by
    simp [FRouting.ExactPhase.pauli]
  change (∏ t : α ⊕ β, FRouting.ExactPhase.pauli (extendKey k t) (i t) (j t)) =
    (∏ t : α, FRouting.ExactPhase.pauli (k t) (i (.inl t)) (j (.inl t))) *
    (1 : Operator (Qubits β)) (i ∘ Sum.inr) (j ∘ Sum.inr)
  rw [Fintype.prod_sum_type]
  simp only [extendKey, Sum.elim_inl, Sum.elim_inr, H]
  congr 1
  by_cases h : i ∘ Sum.inr = (j ∘ Sum.inr : Qubits β)
  · have H' (t : β) : i (.inr t) = j (.inr t) := congrFun h t
    simp [H', Matrix.one_apply, h]
  · have H' : ∃ t : β, i (.inr t) ≠ j (.inr t) := by
      by_contra! h'; exact h (funext h')
    obtain ⟨t, ht⟩ := H'
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht), Matrix.one_apply_ne h]

def relabel {X Y A B L R C D : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (p : Source X Y A B L R) (c : C ≃ A) (d : D ≃ B) : Source X Y C D L R :=
  ⟨p.shared, fun x => Pad.rebase (Equiv.refl L) c (p.alice x),
    fun y => Pad.rebase (Equiv.refl R) d (p.bob y)⟩

theorem relabel_view {X Y A B L R C D : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (p : Source X Y A B L R) (c : C ≃ A) (d : D ≃ B) (x : X) (y : Y) :
    (relabel p c d).view x y = (p.view x y).submatrix (c.prodCongr d) (c.prodCongr d) :=
  Pad.rebase_both (Equiv.refl L) (Equiv.refl R) c d (p.alice x) (p.bob y) p.shared.matrix

def givenSource {n : ℕ} (p : BitProtocol n) :
    Source (Input n × Bit) (Input n) (Register p.aliceMessage) (Register p.bobMessage)
      (Register p.aliceShare) (Register p.bobShare) :=
  ⟨p.shared, fun xs => p.alice xs.1 xs.2, p.bob⟩

def givenState {n : ℕ} (p : BitProtocol n) (x y : Input n) (s : Bit) : Density p.Messages :=
  Basis.output (tensor (p.alice x s) (p.bob y)) p.shared

theorem given_matrix {n : ℕ} (p : BitProtocol n) (x y : Input n) (s : Bit) :
    (givenState p x y s).matrix = p.message x y s :=
  tensor_action _ _ _

/-- A trace-one positive matrix can be prepared locally by a channel
from a trivial register: its Kraus operators are columns of its square root. -/
def prepK {W : Type} [Fintype W] [DecidableEq W] (σ : Density W) (k : W) : Matrix W Unit ℂ :=
  fun i _ => Complement.purificationAmplitude σ i k

theorem prep_complete {W : Type} [Fintype W] [DecidableEq W] (σ : Density W) :
    ∑ k, (prepK σ k)ᴴ * prepK σ k = 1 := by
  ext ⟨⟩ ⟨⟩
  have ht := congrArg Matrix.trace (Complement.purification_gram σ)
  rw [σ.trace_one] at ht
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply] at ht
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, prepK, Matrix.one_apply_eq]
  rw [Finset.sum_comm]
  simpa only [mul_comm] using ht

def prep {W : Type} [Fintype W] [DecidableEq W] (σ : Density W) : Channel Unit W :=
  Pad.ofKraus (prepK σ) (prep_complete σ)

theorem prep_one {W : Type} [Fintype W] [DecidableEq W] (σ : Density W) :
    (prep σ).action 1 = σ.matrix := by
  rw [prep, Pad.ofKraus_action, ← Complement.purification_gram σ]
  ext i j
  simp [prepK, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

def aliceSource {X Y W : Type} [Fintype W] [DecidableEq W] (σ : X → Density W) :
    Source X Y W Unit Unit Unit :=
  ⟨Basis.pure ((),()), fun x => prep (σ x), fun _ =>
    physical (FRouting.FiniteKrausChannel.identity : FRouting.FiniteKrausChannel (Fin 1) Unit Unit)⟩

theorem aliceSource_view {X Y W : Type} [Fintype W] [DecidableEq W] (σ : X → Density W) (x : X) (y : Y) :
    (aliceSource σ).view x y = (σ x).matrix ⊗ₖ (1 : Operator Unit) := by
  have h : (Basis.pure ((),())).matrix = (1 : Operator Unit) ⊗ₖ (1 : Operator Unit) := by
    ext ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
    simp [Basis.pure]
  unfold Source.view aliceSource
  rw [h, Pad.both_tensor, prep_one, physical_action, FRouting.FiniteKrausChannel.identity_action]

/-- On a hit of a uniformly random guess, Alice can choose a physical
state matching the original on authorized pairs and cancelling the residual
distinguishability between the two secrets on every forbidden pair. -/
theorem targets {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} (f : Input n → Input n → Bool)
    (ρ : Input n → Input n → Bit → Density W)
    (hsmall : ∀ x y, f x y = false → ((2^n : ℕ)-1 : ℝ) *
      (traceNorm ((ρ x y 0).matrix - (ρ x y 1).matrix) / 2) ≤ 1) :
    ∃ σ : Input n → Input n → Bit → Density W,
      (∀ x y, f x y = true → ∀ s, σ x y s = ρ x y s) ∧
      (∀ x y, f x y = false →
        ((2^n : ℕ) - 1) • (ρ x y 0).matrix + (σ x y 0).matrix =
        ((2^n : ℕ) - 1) • (ρ x y 1).matrix + (σ x y 1).matrix) := by
  have hp : 1 ≤ 2^n := Nat.one_le_two_pow
  have h x y : ∃ s : Bit → Density W,
      (f x y = true → ∀ z, s z = ρ x y z) ∧
      (f x y = false → ((2^n : ℕ)-1) • (ρ x y 0).matrix + (s 0).matrix =
        ((2^n : ℕ)-1) • (ρ x y 1).matrix + (s 1).matrix) := by
    cases hf : f x y
    · obtain ⟨S,T,hS,hT,hs,ht,he⟩ := correction_states (ρ x y 1).positive (ρ x y 0).positive
        (ρ x y 1).trace_one (ρ x y 0).trace_one ((2^n : ℕ)-1 : ℝ)
        (sub_nonneg.mpr (by exact_mod_cast hp)) (hsmall x y hf)
      refine ⟨fun z => if z=0 then ⟨T,hT,ht⟩ else ⟨S,hS,hs⟩, by simp, ?_⟩
      intro _
      simp only [ite_true, one_ne_zero, ite_false]
      have hcoe : ((2^n : ℕ)-1 : ℝ) = ((2^n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hp, Nat.cast_one]
      simpa only [hcoe, Nat.cast_smul_eq_nsmul] using he.symm
    · exact ⟨ρ x y, fun _ _ => rfl, by simp⟩
  choose σ hσ using h
  exact ⟨σ, fun x y => (hσ x y).1, fun x y => (hσ x y).2⟩

end
end CDS.Quantum.Hidden
