import CDS.QuantumLocal
import CDS.QuantumTeleport

/-! Local Bell measurement with arbitrary side information. Alice sends only
the measured key. Bob sends the remote EPR halves alongside his old message. -/

namespace CDS.Quantum.HiddenTeleport

open Matrix FRouting
open CDS.Quantum.Teleport
open scoped BigOperators Kronecker Classical ComplexOrder
noncomputable section

variable {α B : Type} [Fintype α] [DecidableEq α] [Fintype B] [DecidableEq B]

/-- The state of the extra EPR bank in Alice/Bob order. -/
def epr (α : Type) [Fintype α] [DecidableEq α] : Density (Qubits α × Qubits α) where
  matrix := Matrix.vecMulVec (fun i => tensorEPR i.1 i.2) (fun i => star (tensorEPR i.1 i.2))
  positive := Matrix.posSemidef_vecMulVec_self_star _
  trace_one := by
    let q : Qubits α := fun _ => 0
    have H := congrArg (fun M : Operator (Qubits α) => M q q) (eprAppend_isometry (α:=α))
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply,Matrix.conjTranspose_apply,
      eprAppend,Matrix.vecMulVec,Fintype.sum_prod_type,apply_ite,ite_mul,mul_comm] using H

/-- Embeds the old joint state together with one independent EPR bank. -/
def appendEPR : Matrix ((Qubits α × Qubits α) × (B × Qubits α)) (Qubits α × B) ℂ :=
  fun i j => if i.1.1 = j.1 then (if i.2.1 = j.2 then tensorEPR i.1.2 i.2.2 else 0) else 0

theorem pair_epr (X : Operator (Qubits α × B)) :
    Local.pair X (epr α).matrix = appendEPR (α:=α) (B:=B) * X * (appendEPR (α:=α) (B:=B))ᴴ := by
  ext ⟨⟨q,t⟩,b,c⟩ ⟨⟨q',t'⟩,b',c'⟩
  simp [Local.pair,Local.group,Matrix.kroneckerMap_apply,epr,Matrix.vecMulVec,
    Matrix.mul_apply,Matrix.conjTranspose_apply,appendEPR,apply_ite,
    Fintype.sum_prod_type,Finset.sum_ite_eq,mul_comm,mul_left_comm,mul_assoc]

def swapK (B C : Type) [DecidableEq B] [DecidableEq C] : Matrix (C × B) (B × C) ℂ :=
  fun i j => if i.2 = j.1 then (if i.1 = j.2 then 1 else 0) else 0

theorem swap_complete (B C : Type) [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C] :
    (swapK B C)ᴴ * swapK B C = 1 := by
  ext ⟨b,c⟩ ⟨b',c'⟩
  by_cases hb : b = b' <;> by_cases hc : c = c' <;>
    simp [swapK,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
      Fintype.sum_prod_type,apply_ite,hb,hc] <;> grind

def swapChannel (B C : Type) [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C] :
    Channel (B × C) (C × B) :=
  Pad.ofKraus (fun _ : Unit => swapK B C) (by simpa using swap_complete B C)

def flagged {K I O : Type} [DecidableEq K] (k : K) (M : Matrix O I ℂ) : Matrix (K × O) I ℂ :=
  fun x i => if x.1 = k then M x.2 i else 0

theorem effective_kraus (k : BellKey α) :
    ((bellMeasure (α:=α)).kraus k ⊗ₖ swapK B (Qubits α)) * appendEPR (α:=α) (B:=B) =
      flagged k (branchScale α • (tensorPauli k ⊗ₖ (1 : Operator B))) := by
  ext ⟨out,c,b⟩ ⟨q,b'⟩
  have H (u : BellKey α) (j : Qubits α × Qubits α) :
      (bellMeasure (α:=α)).kraus k u j = if u = k then tensorBell k j else 0 := by rfl
  by_cases hk : out = k
  · subst out
    by_cases hb : b = b'
    · subst b'
      simpa [Matrix.mul_apply,Matrix.kroneckerMap_apply,H,swapK,appendEPR,flagged,
        Fintype.sum_prod_type,Matrix.smul_apply,Matrix.one_apply,apply_ite,ite_mul,mul_ite,
        Finset.sum_ite_eq,Finset.sum_ite_eq'] using tensorBell_teleport_amplitude k c q
    · simp [Matrix.mul_apply,Matrix.kroneckerMap_apply,H,swapK,appendEPR,flagged,
        Fintype.sum_prod_type,Matrix.smul_apply,apply_ite,ite_mul,
        Finset.sum_ite_eq,Finset.sum_ite_eq',hb]
  · simp [Matrix.mul_apply,H,flagged,hk]

theorem flagged_block {I O K : Type} [Fintype I] [DecidableEq K]
    (k i j : K) (u v : O) (T : Matrix O I ℂ) (X : Operator I) :
    (flagged k T * X * (flagged k T)ᴴ) (i,u) (j,v) =
      if i=k ∧ j=k then (T * X * Tᴴ) u v else 0 := by
  by_cases hi : i=k <;> by_cases hj : j=k <;>
    simp [flagged,Matrix.mul_apply,Matrix.conjTranspose_apply,hi,hj]

theorem scale_sq : branchScale α * star (branchScale α) = (Fintype.card (BellKey α) : ℂ)⁻¹ := by
  rw [bellKey_card, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  simp [branchScale, ← mul_pow, ← inv_pow]
  ring_nf

/-- Exact joint output on every input operator, including one entangled
across the two old messages. The classical key is uniform. -/
theorem local_blocks (X : Operator (Qubits α × B)) (i j : BellKey α) (u v : Qubits α × B) :
    ((Local.physical (bellMeasure (α:=α))).both (swapChannel B (Qubits α))
      (Local.pair X (epr α).matrix)) (i,u) (j,v) =
      if i = j then (Fintype.card (BellKey α) : ℂ)⁻¹ *
        ((tensorPauli i ⊗ₖ (1 : Operator B)) * X * (tensorPauli i ⊗ₖ (1 : Operator B))ᴴ) u v
      else 0 := by
  rw [Local.physical,swapChannel,Local.reindexed_both,pair_epr]
  simp only [Fintype.sum_unique]
  have H (K : Matrix (BellKey α × (Qubits α × B)) ((Qubits α × Qubits α) × (B × Qubits α)) ℂ) :
      K * (appendEPR (α:=α) (B:=B) * X * (appendEPR (α:=α) (B:=B))ᴴ) * Kᴴ =
        (K * appendEPR (α:=α) (B:=B)) * X * (K * appendEPR (α:=α) (B:=B))ᴴ := by
    simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [H,effective_kraus]
  simp only [Matrix.sum_apply,flagged_block,Matrix.conjTranspose_smul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]
  by_cases hij : i = j
  · subst j
    have Hs : (starRingEnd ℂ) (branchScale α) * branchScale α = (Fintype.card (BellKey α) : ℂ)⁻¹ :=
      (mul_comm _ _).trans scale_sq
    simp [← mul_assoc,Hs]
  · simp [hij]
    apply Finset.sum_eq_zero
    intro k _
    simp [show ¬(i=k ∧ j=k) from fun h => hij (h.1.trans h.2.symm)]

/-- Identity channels distribute the two halves of one fixed EPR bank. -/
def bank (X Y α : Type) [Fintype α] [DecidableEq α] :
    Local.Source X Y (Qubits α) (Qubits α) (Qubits α) (Qubits α) :=
  ⟨epr α, fun _ => Local.physical FRouting.FiniteKrausChannel.identity,
    fun _ => Local.physical FRouting.FiniteKrausChannel.identity⟩

theorem bank_view {X Y : Type} (x : X) (y : Y) :
    (bank X Y α).view x y = (epr α).matrix := by
  dsimp only [Local.Source.view,bank,Local.physical]
  rw [Local.reindexed_both]
  simp [FRouting.FiniteKrausChannel.identity,FRouting.FiniteKrausChannel.ofIsometry]

variable {X Y L R : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- Jointly realizable teleportation of the complete outgoing Alice register,
with the original Bob register as arbitrary quantum side information. -/
def source (p : Local.Source X Y (Qubits α) B L R) :
    Local.Source X Y (BellKey α) (Qubits α × B) (L × Qubits α) (R × Qubits α) :=
  (p.together (bank X Y α)).map (fun _ => Local.physical (bellMeasure (α:=α)))
    (fun _ => swapChannel B (Qubits α))

theorem source_blocks (p : Local.Source X Y (Qubits α) B L R) (x : X) (y : Y)
    (i j : BellKey α) (u v : Qubits α × B) :
    (source p).view x y (i,u) (j,v) =
      if i = j then (Fintype.card (BellKey α) : ℂ)⁻¹ *
        ((tensorPauli i ⊗ₖ (1 : Operator B)) * p.view x y * (tensorPauli i ⊗ₖ (1 : Operator B))ᴴ) u v
      else 0 := by
  rw [source,Local.Source.map_view,Local.Source.together_view,bank_view]
  exact local_blocks _ _ _ _ _

/-- Operator form of the same law, with an explicit projector for each raw Bell key. -/
theorem source_view (p : Local.Source X Y (Qubits α) B L R) (x : X) (y : Y) :
    (source p).view x y = ∑ k : BellKey α, (Matrix.single k k (1:ℂ)) ⊗ₖ
      ((Fintype.card (BellKey α) : ℂ)⁻¹ •
        ((tensorPauli k ⊗ₖ (1 : Operator B)) * p.view x y * (tensorPauli k ⊗ₖ (1 : Operator B))ᴴ)) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  rw [source_blocks]
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Matrix.single,Matrix.of_apply,
    Matrix.smul_apply,smul_eq_mul]
  by_cases hij : i = j
  · subst j
    simp [ite_mul]
  · simp [hij]
    symm
    apply Finset.sum_eq_zero
    intro k _
    simp [show ¬(k=i ∧ k=j) from fun h => hij (h.1.symm.trans h.2)]

end
end CDS.Quantum.HiddenTeleport
