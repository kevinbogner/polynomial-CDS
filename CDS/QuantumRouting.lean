import CDS.QuantumComplementProtocol

/-! The two receivers in a routing protocol hold opposite sides of one shared
Stinespring dilation. On a true input Bob receives the two ordinary messages
of the perfect disclosure protocol. On a false input Alice receives the two
environments and the purifier, from which she can recover the qubit. -/

namespace CDS.Quantum.Routing

open Matrix
open scoped BigOperators ComplexOrder Kronecker

noncomputable section

variable {n : ℕ} (p : Protocol n)

/-- Take fixed-width isometries of both local encoders and exchange the indicated
registers. Both local decoders can use the classical inputs exchanged in this round. -/
def ofDisclosure : RoutingProtocol n where
  aliceShare := p.aliceShare
  bobShare := p.bobShare
  aliceSent := p.aliceMessage
  bobKept := p.bobMessage
  shared := p.shared
  alice x := Complement.compact (p.alice x)
  alice_isometry x := Complement.compact_complete (p.alice x)
  bob y := Complement.compact (p.bob y)
  bob_isometry y := Complement.compact_complete (p.bob y)
  aliceDecode := Complement.decoder p
  bobDecode := p.recover

theorem block_eq (x y : Input n) (e : Complement.Environment p) :
    (ofDisclosure p).block x y e = Complement.mirrorKraus p x y e := rfl

/-- The two receivers' marginals come from a single normalized joint isometry. -/
theorem joint_isometry (x y : Input n) :
    (Complement.dilation ((ofDisclosure p).block x y))ᴴ *
      Complement.dilation ((ofDisclosure p).block x y) = 1 :=
  Complement.dilation_isometry _ (Complement.mirrorKraus_complete p x y)

theorem bobOutput_eq (x y : Input n) :
    (ofDisclosure p).bobOutput x y = p.recovered x y := by
  funext M
  exact congrArg (p.recover x y).action (Complement.attained p x y M)

theorem aliceOutput_of_private (x y : Input n) (σ : Density p.Messages)
    (h : p.message x y = replace σ) : (ofDisclosure p).aliceOutput x y = id := by
  have recover := Complement.mirror_recovers_private p x y σ h
  funext M
  change (Complement.decoder p x y).action (Complement.environment (Complement.mirrorKraus p x y) M) = M
  simpa [Complement.decoder, recover] using recover.choose_spec M

theorem of_perfect {f : Input n → Input n → Bool} (h : p.Perfect f) :
    (ofDisclosure p).Perfect f ∧ (ofDisclosure p).cost ≤ 3*p.cost + 2*n := by
  constructor
  · intro x y
    cases hxy : f x y with
    | false =>
      obtain ⟨σ, hs⟩ := h.2 x y hxy
      exact aliceOutput_of_private p x y σ hs
    | true => exact (bobOutput_eq p x y).trans (h.1 x y hxy)
  · change 2 * (p.aliceShare+p.bobShare) + p.aliceMessage +
        (p.bobMessage+p.bobShare) + 2*n ≤
      3 * (p.aliceMessage+p.bobMessage+p.aliceShare+p.bobShare) + 2*n
    omega

/-- Apply the exact routing conversion to a polynomial family of disclosure protocols. -/
theorem polynomial
    (h : ∀ n : ℕ, 1 ≤ n → ∀ f : Input n → Input n → Bool,
      ∃ p : Protocol n, p.Perfect f ∧ p.cost ≤ 2^69*n^24) :
    PolynomialRouting := by
  refine ⟨3*2^69+2, ?_⟩
  intro n hn f
  obtain ⟨p,hp,hcost⟩ := h n hn f
  obtain ⟨hexact,hroute⟩ := of_perfect p hp
  refine ⟨_,hexact,hroute.trans ?_⟩
  have hn24 : n ≤ n^24 := by
    simpa using Nat.pow_le_pow_right hn (show 1 ≤ 24 by decide)
  calc
    3*p.cost + 2*n ≤ 3*(2^69*n^24) + 2*n^24 :=
      Nat.add_le_add (Nat.mul_le_mul_left 3 hcost) (Nat.mul_le_mul_left 2 hn24)
    _ = _ := by ring

end
end CDS.Quantum.Routing
