import CDS.QuantumHiddenBranches
import CDS.QuantumContinuity

/-! Averaging the actual message operators over the complete hidden seed.
On an authorized input a physical decoder reads the original state. On a
forbidden input the correction equalizes the entire referee register. -/

namespace CDS.Quantum.Hidden
open Matrix Teleport Local Parallel
open scoped BigOperators Kronecker Matrix.Norms.L2Operator Classical ComplexOrder
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

def order : (Positions α × (Bool × Qubits α)) ≃ (Label α × Qubits α) :=
  (Equiv.prodAssoc _ _ _).symm

def labels (X : Operator (Qubits α)) : Operator (Positions α × (Bool × Qubits α)) :=
  ∑ v : Label α, letter v (mask (selectedKey v) X)

def labeledState (X : Operator (Qubits α)) : Operator (Positions α × (Bool × Qubits α)) :=
  (Fintype.card (Label α) : ℝ)⁻¹ • labels X

theorem seal_eq_pack (X : Operator (Qubits α)) :
    labeledState X = (pack X).submatrix order order := by
  ext ⟨u,b,i⟩ ⟨v,c,j⟩
  change _ = pack X ((u,b),i) ((v,c),j)
  rw [pack_apply]
  have h (t : Label α) : letter t (mask (selectedKey t) X) (u,b,i) (v,c,j) =
      if t = (u,b) ∧ t = (v,c) then mask (selectedKey t) X i j else 0 := by
    rcases t with ⟨a,d⟩
    simp only [letter, Matrix.kronecker_apply, Pad.basisProjector, Matrix.single_apply, Prod.ext_iff]
    split_ifs <;> simp_all <;> grind
  simp only [labeledState, labels, Matrix.smul_apply, Matrix.sum_apply, h, ← Complex.coe_smul, smul_eq_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  by_cases hh : (u,b) = (v,c)
  · rw [← hh]
    simp
  · rw [ite_eq_right hh]
    simp [show ∀ t : Label α, ¬ (t = (u,b) ∧ t = (v,c)) from fun t h => hh (h.1.symm.trans h.2)]

def readPhysical : Channel (Positions α × (Bool × Qubits α)) (Qubits α) :=
  Pad.rebase order (Equiv.refl _) read

theorem read_seal (X : Operator (Qubits α)) : readPhysical.action (labeledState X) = X := by
  rw [readPhysical, seal_eq_pack, Pad.rebase_action, read_pack]
  rfl

theorem labels_smul (c : ℝ) (X : Operator (Qubits α)) : labels (c • X) = c • labels X := by
  simp only [labels, mask, letter, Matrix.mul_smul, Matrix.smul_mul, Matrix.kronecker_smul,
    Finset.smul_sum]

theorem labels_sum {J : Type} [Fintype J] (X : J → Operator (Qubits α)) :
    labels (∑ j, X j) = ∑ j, labels (X j) := by
  ext u v
  simp only [labels, mask, letter, Matrix.sum_mul, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Finset.mul_sum]
  exact Finset.sum_comm

def averageBranch {n : ℕ} (p : BitProtocol n) (σ : TargetFamily p) (x y : Input n) (t : Bit) :=
  (Fintype.card (Input n × Seed (Wires p)) : ℝ)⁻¹ •
    ∑ gs : Input n × Seed (Wires p), (branch p σ gs.1 gs.2).view (x,t) y

/-- All of Alice's and Bob's messages encode precisely the normalized state
on one successful guess and the ordinary state on all other guesses. -/
theorem averageBranch_eq {n : ℕ} (p : BitProtocol n) (σ : TargetFamily p)
    (x y : Input n) (t : Bit) :
    averageBranch p σ x y t = labeledState (((2^n : ℕ) : ℝ)⁻¹ •
      (((2^n : ℕ)-1) • (oldState p x y t).matrix + (σ x y t).matrix)) := by
  let X := (oldState p x y t).matrix
  let Y g := (σ x g t).matrix
  have hc : Fintype.card (Input n) = 2^n := by simp [Input]
  have hk : Fintype.card (Seed (Wires p)) = Fintype.card (Label (Wires p)) := by
    simp only [Seed, Label, Fintype.card_prod]; exact mul_comm _ _
  have h (g : Input n) : (∑ s : Seed (Wires p), (branch p σ g s).view (x,t) y) =
      labels (if g=y then Y g else X) := by
    simp_rw [branch_view]
    have a := sum_seed_view (extendKey (β := Fin p.bobMessage)) (id : BellKey (Wires p) → _)
      (decide (g=y)) X (Y g)
    simpa only [X, Y, decide_eq_true_eq, labels, id_eq] using a
  unfold averageBranch
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, hk, hc]
  simp_rw [h]
  rw [← labels_sum, sum_guess, hc]
  unfold labeledState
  rw [labels_smul, smul_smul, _root_.mul_inv_rev]

theorem repaired_laws {n : ℕ} (p : BitProtocol n) (f : Input n → Input n → Bool) (δ : ℝ)
    (hno : ∀ x y, f x y = false → traceNorm (p.message x y 0 - p.message x y 1) / 2 ≤ δ)
    (hsmall : (((2^n : ℕ) : ℝ) - 1) * δ ≤ 1) :
    ∃ σ : TargetFamily p,
      (∀ x y, f x y = true → ∀ t, readPhysical.action (averageBranch p σ x y t) =
        (oldState p x y t).matrix) ∧
      (∀ x y, f x y = false → averageBranch p σ x y 0 = averageBranch p σ x y 1) := by
  have hp : 1 ≤ 2^n := Nat.one_le_two_pow
  have ht x y (h : f x y = false) : (((2^n : ℕ) : ℝ)-1) *
      (traceNorm ((oldState p x y 0).matrix - (oldState p x y 1).matrix) / 2) ≤ 1 := by
    have H : (oldState p x y 0).matrix - (oldState p x y 1).matrix =
        Matrix.reindex (messageWire p).symm (messageWire p).symm (p.message x y 0 - p.message x y 1) := by
      change ((givenState p x y 0).matrix.submatrix _ _ - (givenState p x y 1).matrix.submatrix _ _) = _
      rw [given_matrix, given_matrix]
      rfl
    rw [H, Continuity.norm_reindex]
    exact (mul_le_mul_of_nonneg_left (hno x y h) (sub_nonneg.mpr (by exact_mod_cast hp))).trans hsmall
  obtain ⟨σ, yes, no⟩ := targets f (oldState p) ht
  refine ⟨σ, ?_, ?_⟩
  · intro x y h t
    rw [averageBranch_eq, read_seal, yes x y h t, ← succ_nsmul, Nat.sub_add_cancel hp,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  · intro x y h
    rw [averageBranch_eq, averageBranch_eq, no x y h]

end
end CDS.Quantum.Hidden
