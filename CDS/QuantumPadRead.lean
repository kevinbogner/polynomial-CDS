import CDS.QuantumPadOperations
import CDS.QuantumPadLaw

namespace CDS.Quantum.Pad

open Matrix
open scoped BigOperators ComplexOrder Kronecker Classical

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def outcome (b : Bool) : Qubit := finTwoEquiv.symm b

def decoded (t : Qubit × Qubit) : Key := (finTwoEquiv t.1, finTwoEquiv t.2)

def quantumRead (C : Channel I Qubit) : Channel (Qubit × (I × I)) Qubit :=
  Local.seq (Local.tensor (idChannel Qubit) (Local.tensor C C)) (readChannel decoded)

def measurement (C : Channel I Qubit) (ρ : Bool → Density I) (b j : Bool) : ℝ :=
  ((C.action (ρ b).matrix) (outcome j) (outcome j)).re

theorem measure_pos (C : Channel I Qubit) (ρ : Bool → Density I) (b j : Bool) :
    0 ≤ measurement C ρ b j := ((Basis.output C (ρ b)).positive.diag_nonneg (i:=outcome j)).1

theorem measure_total (C : Channel I Qubit) (ρ : Bool → Density I) (b : Bool) :
    ∑ j, measurement C ρ b j = 1 := by
  let d := Basis.output C (ρ b)
  have ht := congrArg Complex.re d.trace_one
  change ∑ j, (d.matrix (finTwoEquiv.symm j) (finTwoEquiv.symm j)).re = _
  rw [finTwoEquiv.symm.sum_comp (fun j => (d.matrix j j).re), ← Complex.re_sum]
  exact ht

theorem measure_entry (C : Channel I Qubit) (ρ : Bool → Density I) (b j : Bool) :
    (C.action (ρ b).matrix) (outcome j) (outcome j) = (measurement C ρ b j : ℂ) := by
  let d := Basis.output C (ρ b)
  have h := (d.positive.diag_nonneg (i:=outcome j)).2
  apply Complex.ext
  · rfl
  · exact h.symm

omit [DecidableEq I] in
theorem action_sum {K O : Type} [Fintype O] [Fintype K] [DecidableEq I]
    (C : Channel I O) (f : K → Operator I) : C.action (∑ k, f k) = ∑ k, C.action (f k) := by
  simp only [Channel.action, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

theorem action_smul {O : Type} [Fintype O] (C : Channel I O) (c : ℂ) (M : Operator I) :
    C.action (c • M) = c • C.action M := by simp [Channel.action, Finset.smul_sum]

theorem read_key_branch (C : Channel I Qubit) (ρ : Bool → Density I) (k : Key) (M : Operator Qubit) :
    (quantumRead C).action (cipher k M ⊗ₖ ((ρ k.1).matrix ⊗ₖ (ρ k.2).matrix)) =
      ∑ j : Key, (((measurement C ρ k.1 j.1 * measurement C ρ k.2 j.2 : ℝ) : ℂ)) •
        decipher j (cipher k M) := by
  rw [quantumRead, Local.seq_action, Local.tensor_action, both_tensor, id_action,
    Local.tensor_action, both_tensor, read_action]
  let e := finTwoEquiv.symm.prodCongr finTwoEquiv.symm
  rw [← e.sum_comp (fun t => decipher (decoded t) (fun i j =>
    (cipher k M ⊗ₖ ((C.action (ρ k.1).matrix) ⊗ₖ (C.action (ρ k.2).matrix))) (i,t) (j,t)))]
  apply Finset.sum_congr rfl
  intro t _
  have eb : decoded (e t) = t := by ext <;> simp [e,decoded]
  rw [eb]
  have block : (fun i j =>
      (cipher k M ⊗ₖ ((C.action (ρ k.1).matrix) ⊗ₖ (C.action (ρ k.2).matrix)))
        (i,e t) (j,e t)) =
      (((measurement C ρ k.1 t.1 * measurement C ρ k.2 t.2 : ℝ) : ℂ)) • cipher k M := by
    ext i j
    change cipher k M i j *
      ((C.action (ρ k.1).matrix) (outcome t.1) (outcome t.1) *
        (C.action (ρ k.2).matrix) (outcome t.2) (outcome t.2)) = _
    rw [measure_entry, measure_entry]
    simp [Matrix.smul_apply, mul_comm]
  rw [block]
  simp [decipher]

theorem quantumRead_cipher (C : Channel I Qubit) (ρ : Bool → Density I) (M : Operator Qubit) :
    (quantumRead C).action (quantumCipher (fun b => (ρ b).matrix) M) =
      keyRecovery (keyProb (measurement C ρ)) M := by
  unfold quantumCipher keyRecovery
  rw [action_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [action_smul, read_key_branch, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [keyProb, smul_smul, mul_assoc]

theorem keyRecovery_exact {P : Bool → Bool → ℝ} (pos : ∀ b j, 0 ≤ P b j)
    (total : ∀ b, ∑ j, P b j = 1) (wrong : ∀ b j, j ≠ b → P b j ≤ 0) :
    keyRecovery (keyProb P) = id := by
  funext M
  have term (t : Key × Key) : (keyProb P t : ℂ) • decipher t.2 (cipher t.1 M) =
      (keyProb P t : ℂ) • M := by
    rcases t with ⟨⟨a,b⟩,⟨c,d⟩⟩
    by_cases hac : a=c <;> by_cases hbd : b=d
    · subst c; subst d; simp
    · have h := le_antisymm (wrong b d (Ne.symm hbd)) (pos b d)
      simp [keyProb, h]
    · have h := le_antisymm (wrong a c (Ne.symm hac)) (pos a c)
      simp [keyProb, h]
    · have h := le_antisymm (wrong a c (Ne.symm hac)) (pos a c)
      simp [keyProb, h]
  have ht : (∑ t, (keyProb P t : ℂ)) = 1 := by exact_mod_cast keyProb_total total
  simp only [keyRecovery, term, ← Finset.sum_smul, ht, one_smul, id_eq]

end
end CDS.Quantum.Pad
