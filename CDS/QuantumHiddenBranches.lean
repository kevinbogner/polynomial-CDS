import CDS.QuantumHiddenSources
import CDS.QuantumHiddenSelect
import CDS.QuantumHiddenTeleport

/-! The two simultaneous local encoders for a fixed guess and masking seed.
The first bank teleports Alice's old message and keeps Bob's as side information.
The second bank teleports the entire state Alice prepares for the guessed input. -/

namespace CDS.Quantum.Hidden
open Matrix Teleport Local Parallel
open scoped BigOperators Kronecker Classical ComplexOrder
noncomputable section

abbrev Wires {n : ℕ} (p : BitProtocol n) := Fin p.aliceMessage ⊕ Fin p.bobMessage
abbrev TargetFamily {n : ℕ} (p : BitProtocol n) :=
  Input n → Input n → Bit → Density (Qubits (Wires p))

/-- The given bit-protocol state in the qubit ordering of the selected bank. -/
def oldState {n : ℕ} (p : BitProtocol n) (x y : Input n) (s : Bit) : Density (Qubits (Wires p)) :=
  Pad.rebaseDensity (messageWire p) (givenState p x y s)

def oldWires {n : ℕ} (p : BitProtocol n) :=
  relabel (givenSource p) (wire _) (wire _)

def oldBank {n : ℕ} (p : BitProtocol n) :=
  relabel (HiddenTeleport.source (oldWires p)) (Equiv.refl _) axes

def targetBank {n : ℕ} (p : BitProtocol n) (σ : TargetFamily p) (g : Input n) :=
  relabel (HiddenTeleport.source (aliceSource (Y:=Input n)
      (fun xs : Input n × Bit => σ xs.1 g xs.2)))
    (Equiv.refl _) (Equiv.prodUnique (Qubits (Wires p)) Unit).symm

theorem oldState_wires {n : ℕ} (p : BitProtocol n) (x y : Input n) (s : Bit) :
    (oldState p x y s).matrix = ((oldWires p).view (x,s) y).submatrix axes axes := by
  rw [oldState,oldWires,relabel_view]
  change ((givenState p x y s).matrix).submatrix _ _ = _
  rw [given_matrix]
  rfl

theorem oldBank_view {n : ℕ} (p : BitProtocol n) (x y : Input n) (s : Bit) :
    (oldBank p).view (x,s) y = ∑ k : BellKey (Fin p.aliceMessage), Pad.basisProjector k ⊗ₖ
      ((Fintype.card (BellKey (Fin p.aliceMessage)) : ℂ)⁻¹ •
        mask (extendKey k) (oldState p x y s).matrix) := by
  rw [oldBank,relabel_view,HiddenTeleport.source_view,oldState_wires]
  have H (k : BellKey (Fin p.aliceMessage)) :
      mask (extendKey (β:=Fin p.bobMessage) k) (((oldWires p).view (x,s) y).submatrix axes axes) =
      ((tensorPauli k ⊗ₖ (1 : Operator (Qubits (Fin p.bobMessage)))) * (oldWires p).view (x,s) y *
        (tensorPauli k ⊗ₖ (1 : Operator (Qubits (Fin p.bobMessage))))ᴴ).submatrix axes axes := by
    rw [mask,pauli_extend,Matrix.conjTranspose_submatrix]
    simp only [Matrix.submatrix_mul_equiv]
  simp_rw [H]
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [Matrix.sum_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Matrix.smul_apply,Pad.basisProjector]
  rfl

theorem targetBank_view {n : ℕ} (p : BitProtocol n) (σ : TargetFamily p) (g x y : Input n) (s : Bit) :
    (targetBank p σ g).view (x,s) y = ∑ k : BellKey (Wires p), Pad.basisProjector k ⊗ₖ
      ((Fintype.card (BellKey (Wires p)) : ℂ)⁻¹ • mask k (σ x g s).matrix) := by
  rw [targetBank,relabel_view,HiddenTeleport.source_view,aliceSource_view]
  simp only [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,Matrix.conjTranspose_one,
    Matrix.one_mul]
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [Matrix.sum_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,
    Pad.basisProjector,mask,Equiv.prodCongr_apply]
  apply Finset.sum_congr rfl
  intro k _
  change _ * (_ • ((_ : Operator (Qubits (Wires p))) u v * (1 : Operator Unit) () ())) = _
  simp

/-- Each sender's private share for one fixed branch. -/
abbrev LeftShare {n : ℕ} (p : BitProtocol n) :=
  (Register p.aliceShare × Qubits (Fin p.aliceMessage)) × (Unit × Qubits (Wires p))
abbrev RightShare {n : ℕ} (p : BitProtocol n) :=
  (Register p.bobShare × Qubits (Fin p.aliceMessage)) × (Unit × Qubits (Wires p))

/-- The two sources are independent. Alice publishes both masked keys and
Bob publishes the padded state in the position determined by the guess. -/
def branch {n : ℕ} (p : BitProtocol n) (σ : TargetFamily p) (g : Input n) (seed : Seed (Wires p)) :
    Source (Input n × Bit) (Input n) (Positions (Wires p)) (Bool × Qubits (Wires p))
      (LeftShare p) (RightShare p) :=
  ((oldBank p).together (targetBank p σ g)).map
    (fun _ => Pad.classicalChannel (announceKeys extendKey id seed))
    (fun y => sendBank (decide (g=y)) seed)

theorem branch_view {n : ℕ} (p : BitProtocol n) (σ : TargetFamily p) (g : Input n)
    (seed : Seed (Wires p)) (x y : Input n) (s : Bit) :
    (branch p σ g seed).view (x,s) y =
      rawAverage (BellKey (Fin p.aliceMessage)) (BellKey (Wires p)) (fun u v =>
        let hit := decide (g=y)
        let announced := announce hit (extendKey u) v seed
        letter announced (mask (selectedKey announced)
          (if hit then (σ x g s).matrix else (oldState p x y s).matrix))) := by
  rw [branch,Source.map_view,Source.together_view,oldBank_view,targetBank_view]
  exact selected_view extendKey id _ seed _ _ (oldState p x y s).trace_one (σ x g s).trace_one

def width {n : ℕ} (p : BitProtocol n) := p.aliceMessage + p.bobMessage

theorem leftShare_card {n : ℕ} (p : BitProtocol n) :
    Fintype.card (LeftShare p) = 2^(p.aliceShare + p.aliceMessage + width p) := by
  simp [LeftShare,Qubits,Wires,Register,width,pow_add]

theorem rightShare_card {n : ℕ} (p : BitProtocol n) :
    Fintype.card (RightShare p) = 2^(p.bobShare + p.aliceMessage + width p) := by
  simp [RightShare,Qubits,Wires,Register,width,pow_add]

theorem positions_card {n : ℕ} (p : BitProtocol n) :
    Fintype.card (Positions (Wires p)) = 2^(4*width p) := by
  rw [Fintype.card_prod,bellKey_card,←pow_add]
  simp [Wires,width]
  omega

theorem bobMessage_card {n : ℕ} (p : BitProtocol n) :
    Fintype.card (Bool × Qubits (Wires p)) = 2^(1+width p) := by
  simp [Qubits,Wires,width,pow_add]

/-- Register identifications used to charge each sender separately. -/
def leftShareEquiv {n : ℕ} (p : BitProtocol n) :
    Register (p.aliceShare + p.aliceMessage + width p) ≃ LeftShare p :=
  Fintype.equivOfCardEq (by rw [leftShare_card]; exact Fintype.card_fin _)

def rightShareEquiv {n : ℕ} (p : BitProtocol n) :
    Register (p.bobShare + p.aliceMessage + width p) ≃ RightShare p :=
  Fintype.equivOfCardEq (by rw [rightShare_card]; exact Fintype.card_fin _)

def positionsEquiv {n : ℕ} (p : BitProtocol n) :
    Register (4*width p) ≃ Positions (Wires p) :=
  Fintype.equivOfCardEq (by rw [positions_card]; exact Fintype.card_fin _)

def bobMessageEquiv {n : ℕ} (p : BitProtocol n) :
    Register (1+width p) ≃ Bool × Qubits (Wires p) :=
  Fintype.equivOfCardEq (by rw [bobMessage_card]; exact Fintype.card_fin _)

end
end CDS.Quantum.Hidden
