import CDS.QuantumPadRead
import CDS.QuantumPadCompilation
import CDS.QuantumParallel

namespace CDS.Quantum.Pad

open Matrix
open scoped BigOperators ComplexOrder Kronecker Classical

noncomputable section

def pairRegister (a : ℕ) : Register (2*a) ≃ Register a × Register a :=
  Fintype.equivOfCardEq (by simp [Register, Fintype.card_prod, two_mul, pow_add])

def cipherRegister (a : ℕ) : Register (2*a+1) ≃ Qubit × (Register a × Register a) :=
  Fintype.equivOfCardEq (by simp [Register, Qubit, Fintype.card_prod, two_mul, pow_add]; ring)

variable {n : ℕ} (p : Parallel.BitProtocol n)

def bitState (x y : Input n) (b : Bool) : Density p.Messages :=
  Basis.output (Local.tensor (p.alice x (keyBit b)) (p.bob y)) p.shared

theorem bitState_matrix (x y : Input n) (b : Bool) :
    (bitState p x y b).matrix = p.message x y (keyBit b) :=
  Local.tensor_action _ _ _

def localEncrypt (x : Input n) (k : Key) :=
  Local.tensor (encryptChannel k) (Local.tensor (p.alice x (keyBit k.1)) (p.alice x (keyBit k.2)))

def quantumOutputOrder := outputOrder (cipherRegister p.aliceMessage) (pairRegister p.bobMessage)

/-- Alice draws the key privately. The only shared resource consists of
two independent copies of the input bit-disclosure resource. -/
def liftBit : Quantum.Protocol n where
  aliceShare := 2*p.aliceShare
  bobShare := 2*p.bobShare
  aliceMessage := 2*p.aliceMessage+1
  bobMessage := 2*p.bobMessage
  shared := rebaseDensity ((pairRegister _).prodCongr (pairRegister _))
    (Local.pairDensity p.shared p.shared)
  alice x := rebase ((Equiv.refl Qubit).prodCongr (pairRegister _)) (cipherRegister _)
    (mixChannels (localEncrypt p x))
  bob y := rebase (pairRegister _) (pairRegister _) (Local.tensor (p.bob y) (p.bob y))
  recover x y := rebase (quantumOutputOrder p) (Equiv.refl Qubit) (quantumRead (p.recover x y))

theorem liftBit_message (x y : Input n) (M : Operator Qubit) :
    (liftBit p).message x y M =
      (quantumCipher (fun b => (bitState p x y b).matrix) M).submatrix (quantumOutputOrder p)
        (quantumOutputOrder p) := by
  let ea := cipherRegister p.aliceMessage
  let eb := pairRegister p.bobMessage
  let es := (pairRegister p.aliceShare).prodCongr (pairRegister p.bobShare)
  let ei := ((Equiv.refl Qubit).prodCongr (pairRegister p.aliceShare)).prodCongr (pairRegister p.bobShare)
  let assoc := Equiv.prodAssoc Qubit (Register p.aliceShare × Register p.aliceShare)
    (Register p.bobShare × Register p.bobShare)
  let S := (M ⊗ₖ (Local.pairDensity p.shared p.shared).matrix).submatrix assoc assoc
  change (rebase ((Equiv.refl Qubit).prodCongr (pairRegister p.aliceShare)) ea
    (mixChannels (localEncrypt p x))).both (rebase (pairRegister p.bobShare) eb
    (Local.tensor (p.bob y) (p.bob y))) (S.submatrix ei ei) = _
  rw [rebase_both, mix_both]
  have fixed (k : Key) : (localEncrypt p x k).both (Local.tensor (p.bob y) (p.bob y)) S =
      (cipher k M ⊗ₖ ((bitState p x y k.1).matrix ⊗ₖ (bitState p x y k.2).matrix)).submatrix
        (wireOrder (Register p.aliceMessage) (Register p.bobMessage))
        (wireOrder (Register p.aliceMessage) (Register p.bobMessage)) := by
    unfold localEncrypt S
    rw [carry, encrypt_action]
    change ((cipher k M ⊗ₖ ((Local.tensor _ _).both (Local.tensor _ _) (Local.pair _ _))).submatrix _ _) = _
    rw [Local.tensor_both_pair, bitState_matrix, bitState_matrix]
    rfl
  simp_rw [fixed]
  ext i j
  simp only [quantumCipher, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  rfl

theorem liftBit_recovered (x y : Input n) :
    (liftBit p).recovered x y = keyRecovery
      (keyProb (measurement (p.recover x y) (bitState p x y))) := by
  funext M
  unfold Protocol.recovered
  rw [liftBit_message]
  change (rebase (quantumOutputOrder p) (Equiv.refl Qubit) (quantumRead (p.recover x y))).action
    ((quantumCipher (fun b => (bitState p x y b).matrix) M).submatrix _ _) = _
  rw [rebase_action, quantumRead_cipher]
  rfl

theorem liftBit_private (x y : Input n) (h : p.message x y 0 = p.message x y 1) :
    ∃ σ : Density (liftBit p).Messages, (liftBit p).message x y = replace σ := by
  have eq : (bitState p x y true).matrix = (bitState p x y false).matrix := by
    simpa [bitState_matrix, keyBit] using h.symm
  obtain ⟨σ,hs⟩ := quantumCipher_private (bitState p x y) eq
  refine ⟨rebaseDensity (quantumOutputOrder p) σ, ?_⟩
  funext M
  rw [liftBit_message, hs]
  rfl

private theorem toOutcome (b : Bool) : Basis.qb (keyBit b) = outcome b := by
  cases b <;> decide

def BitCorrect (x y : Input n) (ε : ℝ) : Prop :=
  ∀ s j : ZMod 2, j ≠ s →
    (((p.recover x y).action (p.message x y s)) (Basis.qb j) (Basis.qb j)).re ≤ ε

theorem measurement_wrong (x y : Input n) {ε : ℝ} (h : BitCorrect p x y ε)
    (b j : Bool) (hj : j ≠ b) : measurement (p.recover x y) (bitState p x y) b j ≤ ε := by
  rw [measurement, bitState_matrix, ← toOutcome]
  exact h _ _ (fun he => hj ((readBit_keyBit j).symm.trans ((congrArg readBit he).trans (readBit_keyBit b))))

theorem liftBit_correct (x y : Input n) {ε : ℝ} (h : BitCorrect p x y ε) :
    DiamondBound ((liftBit p).recovered x y) id (4*ε) := by
  rw [liftBit_recovered]
  exact keyRecovery_bound (measure_pos _ _) (measure_total _ _) ε (measurement_wrong p x y h)

theorem liftBit_exact (x y : Input n) (h : BitCorrect p x y 0) :
    (liftBit p).recovered x y = id := by
  rw [liftBit_recovered]
  exact keyRecovery_exact (measure_pos _ _) (measure_total _ _) (measurement_wrong p x y h)

theorem liftBit_cost : (liftBit p).cost = 2*p.cost+1 := by
  simp only [Protocol.cost, Parallel.BitProtocol.cost, liftBit]
  omega

end
end CDS.Quantum.Pad
