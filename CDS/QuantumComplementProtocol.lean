module

public import CDS.QuantumComplementLocal
public import CDS.QuantumPadRegister
public import CDS.QuantumBasis

@[expose] public section

/-! The two senders can transmit the full complementary channel with
one simultaneous round and at most four times the original qubit cost plus one.
All register dimensions are independent of their classical inputs. -/

namespace CDS.Quantum.Complement

open Matrix
open scoped BigOperators ComplexOrder Kronecker

noncomputable section

variable {n : ℕ} (p : Protocol n)

abbrev Purifier := Register p.aliceShare × Register p.bobShare
abbrev AliceIndex := Register p.aliceMessage × (Qubit × Register p.aliceShare)
abbrev BobIndex := Register p.bobMessage × Register p.bobShare
abbrev AliceEnvironment := AliceIndex p × Purifier p
abbrev Environment := AliceEnvironment p × BobIndex p

def mirrorAliceBits := (p.aliceMessage + (1 + p.aliceShare)) + (p.aliceShare + p.bobShare)
def mirrorBobBits := p.bobMessage + p.bobShare
def mirrorShareBits := p.aliceShare + (p.aliceShare + p.bobShare)

def shareEquiv : Register (mirrorShareBits p) ≃ (Register p.aliceShare × Purifier p) :=
  Fintype.equivOfCardEq (by simp [Register, mirrorShareBits, pow_add])

def aliceEquiv : Register (mirrorAliceBits p) ≃ AliceEnvironment p :=
  Fintype.equivOfCardEq (by simp [Register, mirrorAliceBits, pow_add])

def bobEquiv : Register (mirrorBobBits p) ≃ BobIndex p :=
  Fintype.equivOfCardEq (by simp [Register, mirrorBobBits, pow_add])

def envEquiv := (aliceEquiv p).prodCongr (bobEquiv p)

def regroup : ((Register p.aliceShare × Purifier p) × Register p.bobShare) ≃
    (Purifier p × Purifier p) where
  toFun t := ((t.1.1,t.2),t.1.2)
  invFun t := ((t.1.1,t.2),t.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Global Kraus family in the basis used to transmit both environments.
Alice sends her local Kraus index and the purifying register, Bob his local Kraus index. -/
def mirrorKraus (x y : Input n) (r : Environment p) : Matrix p.Messages Qubit ℂ :=
  (compact (p.alice x) r.1.1 ⊗ₖ compact (p.bob y) r.2) *
    insert (fun i => purificationAmplitude p.shared i r.1.2)

theorem attained (x y : Input n) (X : Operator Qubit) :
    (∑ r, mirrorKraus p x y r * X * (mirrorKraus p x y r)ᴴ) = p.message x y X := by
  let K := compact (p.alice x)
  let L := compact (p.bob y)
  let V := fun t : Purifier p => insert (I := Qubit) (fun i => purificationAmplitude p.shared i t)
  let Z : Operator ((Qubit × Register p.aliceShare) × Register p.bobShare) :=
    ∑ t, V t * X * (V t)ᴴ
  have hZ : Z = (fun a b : (Qubit × Register p.aliceShare) × Register p.bobShare =>
      X a.1.1 b.1.1 * p.shared.matrix (a.1.2,a.2) (b.1.2,b.2)) := insert_purification p.shared X
  change _ = (p.alice x).both (p.bob y) _
  rw [← hZ, ← compact_pair_action]
  let term (a : AliceIndex p) (b : BobIndex p) (t : Purifier p) :=
    let C := K a ⊗ₖ L b
    C * (V t * X * (V t)ᴴ) * Cᴴ
  have oneTerm (r : Environment p) :
      mirrorKraus p x y r * X * (mirrorKraus p x y r)ᴴ = term r.1.1 r.2 r.1.2 := by
    exact conjugate_comp _ _ _
  simp_rw [oneTerm]
  conv_lhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [Z]
  simp_rw [Matrix.mul_sum, Matrix.sum_mul]
  rfl

/-- Complement protocol with an arbitrary referee decoder on the new messages. -/
def mirror (R : Input n → Input n → Channel (Environment p) Qubit) : Protocol n where
  aliceShare := mirrorShareBits p
  bobShare := p.bobShare
  aliceMessage := mirrorAliceBits p
  bobMessage := mirrorBobBits p
  shared := Pad.rebaseDensity (((shareEquiv p).prodCongr (Equiv.refl _)).trans (regroup p))
    (purified p.shared)
  alice x := Pad.rebase ((Equiv.refl Qubit).prodCongr (shareEquiv p)) (aliceEquiv p)
    (localEnvironment (retainPurifier (compact (p.alice x))) (retainPurifier_complete _ (compact_complete _)))
  bob y := Pad.rebase (Equiv.refl _) (bobEquiv p) (localEnvironment _ (compact_complete (p.bob y)))
  recover x y := Pad.rebase (envEquiv p) (Equiv.refl Qubit) (R x y)

theorem mirror_cost (R : Input n → Input n → Channel (Environment p) Qubit) :
    (mirror p R).cost ≤ 4 * p.cost + 1 := by
  change mirrorAliceBits p + mirrorBobBits p + mirrorShareBits p + p.bobShare ≤ _
  simp only [mirrorAliceBits, mirrorBobBits, mirrorShareBits, Protocol.cost]
  omega

set_option maxHeartbeats 1700000 in
theorem mirror_message (R : Input n → Input n → Channel (Environment p) Qubit)
    (x y : Input n) (X : Operator Qubit) :
    (mirror p R).message x y X =
      (environment (mirrorKraus p x y) X).submatrix (envEquiv p) (envEquiv p) := by
  let v := fun u : (Register p.aliceShare × Purifier p) × Register p.bobShare =>
    purificationAmplitude p.shared (u.1.1,u.2) u.1.2
  let Z : Operator ((Qubit × (Register p.aliceShare × Purifier p)) × Register p.bobShare) :=
    fun a b => X a.1.1 b.1.1 * (v (a.1.2,a.2) * star (v (b.1.2,b.2)))
  let ei := (Equiv.refl Qubit).prodCongr (shareEquiv p)
  let ej := Equiv.refl (Register p.bobShare)
  let K := compact (p.alice x)
  let L := compact (p.bob y)
  let A := localEnvironment (retainPurifier (T := Purifier p) K)
    (retainPurifier_complete _ (compact_complete _))
  let B := localEnvironment L (compact_complete _)
  have he : A.both B Z = environment (mirrorKraus p x y) X :=
    mixed_local_complement K L (compact_complete _) (compact_complete _) p.shared X
  rw [← he]
  exact Pad.rebase_both ei ej (aliceEquiv p) (bobEquiv p) A B Z

theorem mirror_recovers_private (x y : Input n) (σ : Density p.Messages)
    (h : p.message x y = replace σ) :
    ∃ D : Channel (Environment p) Qubit,
      ∀ X, D.action (environment (mirrorKraus p x y) X) = X := by
  let K := mirrorKraus p x y
  have he (X : Operator Qubit) : environment (swap K) X = X.trace • σ.matrix := by
    rw [environment_swap, attained, h]
    rfl
  obtain ⟨D,hD⟩ := recover_of_constant_environment (swap K) (0 : Qubit) σ he
  exact ⟨D, fun X => (sum_swap K X) ▸ hD X⟩

private theorem kraus_trace {I O E : Type} [Fintype I] [Fintype O] [Fintype E]
    (K : E → Matrix O I ℂ) (X : Operator I) :
    (∑ e, K e * X * (K e)ᴴ).trace = ((∑ e, (K e)ᴴ * K e) * X).trace := by
  simp_rw [Matrix.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun e _ => Matrix.trace_mul_cycle _ _ _

theorem mirrorKraus_complete (x y : Input n) :
    ∑ k, (mirrorKraus p x y k)ᴴ * mirrorKraus p x y k = 1 := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  rw [← kraus_trace, attained, Matrix.one_mul]
  let K := fun kl : Fin (p.alice x).krausCount × Fin (p.bob y).krausCount =>
    (p.alice x).kraus kl.1 ⊗ₖ (p.bob y).kraus kl.2
  let Z : Operator ((Qubit × Register p.aliceShare) × Register p.bobShare) :=
    fun a b => X a.1.1 b.1.1 * p.shared.matrix (a.1.2,a.2) (b.1.2,b.2)
  have he : p.message x y X = ∑ kl, K kl * Z * (K kl)ᴴ := (Fintype.sum_prod_type (fun kl => K kl * Z * (K kl)ᴴ)).symm
  rw [he, kraus_trace, show (∑ kl, (K kl)ᴴ * K kl) = 1 from Basis.product_complete (p.alice x) (p.bob y),
    Matrix.one_mul]
  change ∑ a : (Qubit × Register p.aliceShare) × Register p.bobShare,
    X a.1.1 a.1.1 * p.shared.matrix (a.1.2,a.2) (a.1.2,a.2) = X.trace
  calc
    _ = X.trace * p.shared.matrix.trace := by
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ = _ := by rw [p.shared.trace_one, mul_one]

def fallback : Channel (Environment p) Qubit :=
  Pad.ofKraus (fun j => Matrix.single (0 : Qubit) j (1 : ℂ)) (by
    simp [Matrix.conjTranspose_single, Matrix.sum_single_one])

/-- Choose exact recovery on every pair on which it is possible. -/
def decoder (x y : Input n) : Channel (Environment p) Qubit := by
  classical
  exact if h : ∃ D : Channel (Environment p) Qubit,
    ∀ X, D.action (environment (mirrorKraus p x y) X) = X then h.choose else fallback p

theorem decoded_private (x y : Input n) (σ : Density p.Messages) (h : p.message x y = replace σ) :
    (mirror p (decoder p)).recovered x y = id := by
  funext X
  have hd := mirror_recovers_private p x y σ h
  have he : (decoder p x y).action (environment (mirrorKraus p x y) X) = X := by
    simpa [decoder, hd] using hd.choose_spec X
  unfold Protocol.recovered
  rw [mirror_message]
  exact (Pad.rebase_action (envEquiv p) (Equiv.refl Qubit) (decoder p x y)
    (environment (mirrorKraus p x y) X)).trans (by simpa using he)

end
end CDS.Quantum.Complement
