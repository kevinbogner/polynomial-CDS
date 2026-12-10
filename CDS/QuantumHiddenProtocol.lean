import CDS.QuantumHiddenAverage
import CDS.QuantumSharedBit
import CDS.QuantumPadLift

/-! Pack the physical hidden-guess construction in a single simultaneous protocol.
Each party holds a copy of the guess, swap, and two Pauli masks. -/

namespace CDS.Quantum.Hidden

open Matrix Teleport Parallel
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} (p : BitProtocol n)

abbrev GuessSeed := Input n × Seed (Wires p)

def guessSeedEquiv : Register (n+1+4*width p) ≃ GuessSeed p :=
  Fintype.equivOfCardEq (by
    simp only [Register, Fintype.card_fin, GuessSeed, Input, Seed, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_bool, Wires, Fintype.card_sum]
    change 2^(n+1+4*width p) = (2^n) * (2 * ((2^2)^width p * (2^2)^width p))
    rw [← pow_mul]
    have hn : n+1+4*width p = n+(1+(2*width p+2*width p)) := by omega
    rw [hn, pow_add, pow_add, pow_add, pow_one])

abbrev PhysicalMessages := Positions (Wires p) × (Bool × Qubits (Wires p))

def physicalMessageEquiv :
    (Register (4*width p) × Register (1+width p)) ≃ PhysicalMessages p :=
  (positionsEquiv p).prodCongr (bobMessageEquiv p)

variable (readout : Channel (PhysicalMessages p) (Qubits (Wires p)))

def physicalDecoder (x y : Input n) :
    Channel (Register (4*width p) × Register (1+width p)) Qubit :=
  Pad.rebase (physicalMessageEquiv p) (.refl Qubit)
    (Local.seq readout (Pad.rebase (messageWire p) (.refl Qubit) (p.recover x y)))

def mixedProtocol (σ : TargetFamily p) : BitProtocol n :=
  SharedChoice.bitProtocol (guessSeedEquiv p) (fun _ => leftShareEquiv p)
    (fun _ => rightShareEquiv p) (fun _ => positionsEquiv p) (fun _ => bobMessageEquiv p)
    (fun s => branch p σ s.1 s.2) (physicalDecoder p readout)

/-- Exact raw physical transcript before the reader is applied. -/
theorem mixedProtocol_message (σ : TargetFamily p) (x y : Input n) (t : Bit) :
    (mixedProtocol p readout σ).message x y t =
      (averageBranch p σ x y t).submatrix (physicalMessageEquiv p) (physicalMessageEquiv p) := by
  apply (SharedChoice.bitProtocol_message (guessSeedEquiv p) (fun _ => leftShareEquiv p)
    (fun _ => rightShareEquiv p) (fun _ => positionsEquiv p) (fun _ => bobMessageEquiv p)
    (fun s => branch p σ s.1 s.2) (physicalDecoder p readout) x y t).trans
  ext i j
  simp only [averageBranch, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply]
  rfl

theorem mixedProtocol_cost (σ : TargetFamily p) :
    (mixedProtocol p readout σ).cost ≤ 32*(p.cost+n+1) := by
  rw [mixedProtocol, SharedChoice.bitProtocol_cost]
  unfold width BitProtocol.cost
  omega

theorem physicalDecoder_correct (x y : Input n) (t : Bit) (M : Operator (PhysicalMessages p))
    (h : readout.action M = (oldState p x y t).matrix) :
    (physicalDecoder p readout x y).action
      (M.submatrix (physicalMessageEquiv p) (physicalMessageEquiv p)) =
        (p.recover x y).action (p.message x y t) := by
  rw [physicalDecoder, Pad.rebase_action, Local.seq_action, h]
  change ((Pad.rebase (messageWire p) (.refl Qubit) _).action
    ((givenState p x y t).matrix.submatrix (messageWire p) (messageWire p))).submatrix _ _ = _
  rw [Pad.rebase_action, given_matrix]
  rfl

/-- The hidden-guess protocol removes all leakage of the bit and preserves the
original decoding statistics on each authorized pair. -/
theorem repair_asymmetric (f : Input n → Input n → Bool) (η δ : ℝ)
    (hyes : ∀ x y, f x y = true → Pad.BitCorrect p x y η)
    (hno : ∀ x y, f x y = false → traceNorm (p.message x y 0 - p.message x y 1) / 2 ≤ δ)
    (hsmall : (((2^n : ℕ) : ℝ) - 1) * δ ≤ 1) :
    ∃ q : BitProtocol n,
      (∀ x y, f x y = true → Pad.BitCorrect q x y η) ∧
      (∀ x y, f x y = false → q.message x y 0 = q.message x y 1) ∧
      q.cost ≤ 32*(p.cost+n+1) := by
  obtain ⟨σ, yes, no⟩ := repaired_laws p f δ hno hsmall
  let q := mixedProtocol p readPhysical σ
  refine ⟨q, ?_, ?_, mixedProtocol_cost p readPhysical σ⟩
  · intro x y h s j hj
    have H := physicalDecoder_correct p readPhysical x y s _ (yes x y h s)
    change (((physicalDecoder p readPhysical x y).action
      ((mixedProtocol p readPhysical σ).message x y s)) _ _).re ≤ η
    rw [mixedProtocol_message, H]
    exact hyes x y h s j hj
  · intro x y h
    change (mixedProtocol p readPhysical σ).message x y 0 = (mixedProtocol p readPhysical σ).message x y 1
    rw [mixedProtocol_message, mixedProtocol_message, no x y h]

theorem repair (f : Input n → Input n → Bool) (ε : ℝ)
    (h : p.Errors f ε) (hsmall : (((2^n : ℕ) : ℝ) - 1) * ε ≤ 1) :
    ∃ q : BitProtocol n,
      (∀ x y, f x y = true → Pad.BitCorrect q x y ε) ∧
      (∀ x y, f x y = false → q.message x y 0 = q.message x y 1) ∧
      q.cost ≤ 32*(p.cost+n+1) :=
  repair_asymmetric p f ε ε h.1 h.2 hsmall

end
end CDS.Quantum.Hidden
