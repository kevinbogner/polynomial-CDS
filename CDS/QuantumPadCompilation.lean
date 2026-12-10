module

public import CDS.QuantumPadView
public import CDS.QuantumPadRegister

@[expose] public section

namespace CDS.Quantum.Pad

open Matrix
open scoped BigOperators ComplexOrder Classical

noncomputable section

section Hybrid

variable {S A B : Type} [Fintype S] [Nonempty S] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]
variable (c : CDS.Protocol (Input n) (Input n) S A B)

/-- Corollary 4 uses a separate shared tape for each key bit. Only Alice
uses the local key, both for encryption and for her two classical labels. -/
def hybrid : HybridProtocol n (S × S) (A × A) (B × B) where
  alice x k t := aliceLabel c x (k,t)
  bob y t := (c.bob y t.1, c.bob y t.2)
  recover x y := rebase (wireOrder A B) (Equiv.refl Qubit) (readChannel (guessKey c x y))

theorem hybrid_message (x y : Input n) (M : Operator Qubit) :
    (hybrid c).message x y M =
      (ciphertext (keyLaw c x y) M).submatrix (wireOrder A B) (wireOrder A B) := by
  classical
  rw [← message_view c x y M, encode]
  rfl

theorem hybrid_perfect {f : Input n → Input n → Bool} (hc : c.Perfect f) :
    (hybrid c).Perfect f := by
  constructor
  · intro x y hxy M
    rw [hybrid_message]
    exact (rebase_action (wireOrder A B) (Equiv.refl Qubit) _ _).trans
      (congrArg (fun N => N.submatrix (Equiv.refl Qubit) (Equiv.refl Qubit))
        (read_ciphertext _ _ (keyLaw_sum c x y) (keyLaw_correct c x y hc hxy) M))
  · intro x y hxy
    let w := keyLaw c x y (false,false)
    have hw (v) : 0 ≤ w v :=
      mul_nonneg (Complex.zero_le_real.mpr (CDS.mass_nonneg _ _))
        (Complex.zero_le_real.mpr (CDS.mass_nonneg _ _))
    let σ := mixedWithTranscript w hw (keyLaw_sum c x y (false,false))
    refine ⟨rebaseDensity (wireOrder A B) σ, ?_⟩
    funext M
    rw [hybrid_message, ciphertext_replacement (keyLaw c x y) w (keyLaw_private c x y hc hxy)
      hw (keyLaw_sum c x y (false,false))]
    rfl

end Hybrid

variable {n r a b : ℕ} {R : Type} [Fintype R] [Nonempty R]
variable (p : CDS.Protocol (Input n) (Input n) R (Register a) (Register b))
variable (et : Register (2*r) ≃ (R × R))
variable (ea : Register (2*a+1) ≃ Qubit × (Register a × Register a))
variable (eb : Register (2*b) ≃ Register b × Register b)

abbrev outputOrder := (ea.prodCongr eb).trans (wireOrder (Register a) (Register b))

/-- Compile the hybrid protocol to local channels. Only the two CDS tapes are shared.
Alice samples the key in her local channel. -/
def compile : Quantum.Protocol n where
  aliceShare := 2*r
  bobShare := 2*r
  aliceMessage := 2*a+1
  bobMessage := 2*b
  shared := rebaseDensity (et.prodCongr et) (tapeState (R × R))
  alice x := rebase ((Equiv.refl Qubit).prodCongr et) ea
    (mixChannels (fun k => sendChannel (fun _ => k) (fun t => aliceLabel p x (k,t))))
  bob y := rebase et eb (classicalChannel (fun t : R × R => (p.bob y t.1,p.bob y t.2)))
  recover x y := rebase (outputOrder ea eb) (Equiv.refl Qubit) (readChannel (guessKey p x y))

theorem compile_message (x y : Input n) (M : Operator Qubit) :
    (compile p et ea eb).message x y M =
      (ciphertext (keyLaw p x y) M).submatrix (outputOrder ea eb) (outputOrder ea eb) := by
  let C := fun k : Key => sendChannel (fun _ : R × R => k) (fun t => aliceLabel p x (k,t))
  let D := classicalChannel (fun t : R × R => (p.bob y t.1, p.bob y t.2))
  let ei := (Equiv.refl Qubit).prodCongr et
  change (rebase ei ea (mixChannels C)).both (rebase et eb D)
    ((start (R × R) M).submatrix (ei.prodCongr et) (ei.prodCongr et)) = _
  rw [rebase_both, mix_both]
  have h : (∑ k : Key, (4:ℂ)⁻¹ • (C k).both D (start (R × R) M)) = (hybrid p).message x y M := by
    unfold HybridProtocol.message
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [C, D]
    rw [encode, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [smul_smul, Fintype.card_prod Key, show Fintype.card Key = 4 from rfl, Nat.cast_mul,
      Nat.cast_ofNat, mul_inv]
    rfl
  rw [h, hybrid_message]
  rfl

theorem compile_perfect {f : Input n → Input n → Bool} (hp : p.Perfect f) :
    (compile p et ea eb).Perfect f := by
  constructor
  · intro x y hxy
    funext M
    unfold Protocol.recovered
    rw [compile_message]
    change (rebase (outputOrder ea eb) (Equiv.refl Qubit) (readChannel (guessKey p x y))).action
      ((ciphertext (keyLaw p x y) M).submatrix (outputOrder ea eb) (outputOrder ea eb)) = M
    rw [rebase_action, read_ciphertext _ _ (keyLaw_sum p x y) (keyLaw_correct p x y hp hxy)]
    rfl
  · intro x y hxy
    let w := keyLaw p x y (false,false)
    have hw (v) : 0 ≤ w v := by
      exact mul_nonneg (Complex.zero_le_real.mpr (CDS.mass_nonneg _ _))
        (Complex.zero_le_real.mpr (CDS.mass_nonneg _ _))
    let σ := mixedWithTranscript w hw (keyLaw_sum p x y (false,false))
    refine ⟨rebaseDensity (outputOrder ea eb) σ, ?_⟩
    funext M
    rw [compile_message, ciphertext_replacement (keyLaw p x y) w (keyLaw_private p x y hp hxy)
      hw (keyLaw_sum p x y (false,false))]
    rfl

/-- Disclosing the two key bits uses two copies of the classical CDS and one encrypted qubit.
Count both copies of the shared tapes. Alice samples her key locally. -/
theorem compile_cost : (compile p et ea eb).cost = 2*(a+b)+4*r+1 := by
  change (2*a+1)+(2*b)+(2*r)+(2*r) = _
  omega

section Padding

variable {X Y S A B : Type} [Nonempty A] [Nonempty B]
variable (c : CDS.Protocol X Y S A B) (ma : A ↪ Register a) (mb : B ↪ Register b)

/-- Pad the bit messages to their declared widths. The receiver decodes the
padding only on values produced by the two injective encodings. -/
def padMessages : CDS.Protocol X Y S (Register a) (Register b) where
  alice x s t := ma (c.alice x s t)
  bob y t := mb (c.bob y t)
  decode x y u v := c.decode x y (Function.invFun ma u) (Function.invFun mb v)

theorem pad_perfect {f : X → Y → Bool} (hc : c.Perfect f) :
    (padMessages c ma mb).Perfect f := by
  constructor
  · intro x y hxy s t
    change c.decode x y (Function.invFun ma (ma _)) (Function.invFun mb (mb _)) = _
    rw [Function.leftInverse_invFun ma.injective, Function.leftInverse_invFun mb.injective]
    exact hc.1 x y hxy s t
  · intro x y hxy v
    let m : A × B ↪ Register a × Register b := ma.prodMap mb
    change Nat.card {t : S // m (c.view x y 0 t) = v} =
      Nat.card {t : S // m (c.view x y 1 t) = v}
    by_cases h : ∃ w, m w = v
    · obtain ⟨w,rfl⟩ := h
      simpa only [EmbeddingLike.apply_eq_iff_eq] using hc.2 x y hxy w
    · have h0 (s : ZMod 2) : IsEmpty {t : S // m (c.view x y s t) = v} :=
        ⟨fun t => h ⟨_,t.2⟩⟩
      simp only [Nat.card_of_isEmpty (α := {t : S // m (c.view x y 0 t) = v}),
        Nat.card_of_isEmpty (α := {t : S // m (c.view x y 1 t) = v})]

end Padding


/-- Two independent classical CDS invocations and the encrypted qubit give
a concrete simultaneous quantum protocol for the same predicate. -/
theorem of_classical {n r a b : ℕ} {R A B : Type}
    {f : Input n → Input n → Bool} (c : CDS.Protocol (Input n) (Input n) R A B)
    (hc : c.Perfect f) (bits : c.Bits r a b) :
    ∃ q : Quantum.Protocol n, q.Perfect f ∧ q.aliceMessage = 2*a+1 ∧ q.bobMessage = 2*b ∧
      q.aliceShare = 2*r ∧ q.bobShare = 2*r ∧ q.cost = 2*(a+b)+4*r+1 := by
  obtain ⟨fr,fa,fb,cardR,cardA,cardB⟩ := bits
  let : Fintype R := Fintype.ofFinite R
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  have : Nonempty R := Nat.card_pos_iff.mp (by rw [cardR]; positivity) |>.1
  let : Nonempty A := ⟨c.alice default 0 (Classical.arbitrary R)⟩
  let : Nonempty B := ⟨c.bob default (Classical.arbitrary R)⟩
  obtain ⟨ma⟩ : Nonempty (A ↪ Register a) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact cardA)
  obtain ⟨mb⟩ : Nonempty (B ↪ Register b) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact cardB)
  have hcard : Fintype.card R = 2^r := by simpa only [Nat.card_eq_fintype_card] using cardR
  obtain ⟨et⟩ : Nonempty (Register (2*r) ≃ (R × R)) := Fintype.card_eq.mp (by
    simp [Register, Fintype.card_prod, hcard, two_mul, pow_add])
  obtain ⟨ea⟩ : Nonempty (Register (2*a+1) ≃ Qubit × (Register a × Register a)) :=
    Fintype.card_eq.mp (by simp [Register, Qubit, Fintype.card_prod, pow_add, two_mul]; ring)
  obtain ⟨eb⟩ : Nonempty (Register (2*b) ≃ Register b × Register b) :=
    Fintype.card_eq.mp (by simp [Register, Fintype.card_prod, pow_add, two_mul])
  exact ⟨_, compile_perfect (padMessages c ma mb) et ea eb (pad_perfect c ma mb hc),
    rfl, rfl, rfl, rfl, compile_cost _ _ _ _⟩


end
end CDS.Quantum.Pad
