module

public import Mathlib

@[expose] public section

/-!
# Perfect classical CDS with polynomial communication and shared randomness: the statements

Fix a predicate `f` on two inputs of `n` bits. Alice has the input `x` and a
secret bit, and Bob has the input `y`. They share a tape of fair bits that the
referee does not see, and each sends one message to the referee, who knows
`x`, `y` and `f`. The referee must learn the secret if `f x y` is true and
nothing about it if `f x y` is false.

This file states the three classical results and the two quantum results of the paper. The proofs are in `Proofs.lean`.

* `ApproximateDisclosure` (Theorem 1): every predicate has a protocol with both
  errors at most `1 / 100` that communicates at most `2 ^ 54 * n ^ 23` bits
  and uses at most `2 ^ 54 * n ^ 23` fair bits.
* `ExactFromConstantError` (Theorem 2): a protocol with both errors at most
  `1 / 100`, messages of `a` and `b` bits and `r` fair bits becomes a perfect
  protocol that communicates at most `600 (n + 1) (a + b) + 1` bits and uses
  at most `400 (n + 1) (r + a + b + 1)` fair bits.
* `PerfectDisclosure` (Corollary 3): every predicate has a perfect protocol
  that communicates at most `2 ^ 66 * n ^ 24` bits and uses at most
  `2 ^ 66 * n ^ 24` fair bits.
* `Quantum.PolynomialDisclosureAndRouting` (Corollary 4) gives perfect one-qubit
  disclosure, routing and distributed measurement at polynomial cost.
* `Quantum.ExactFromConstantError` (Proposition 5) converts any simultaneous
  one-qubit protocol with both raw diamond errors at most 1/100 into a perfect
  protocol with total qubit cost at most a universal constant times
  `(n + 1) * (p.cost + 1)`.
-/

namespace CDS

/-- A protocol for inputs from `X` and `Y`: the message of Alice, who has her
input, the secret and the tape, the message of Bob, who has his input and the
tape, and the guess of the referee, who has both inputs and both messages. -/
structure Protocol (X Y R A B : Type) where
  alice : X → ZMod 2 → R → A
  bob : Y → R → B
  decode : X → Y → A → B → ZMod 2

variable {X Y R A B : Type}

/-- The transcript: both messages. -/
def Protocol.view (p : Protocol X Y R A B) (x : X) (y : Y) (s : ZMod 2) (r : R) : A × B :=
  (p.alice x s r, p.bob y r)

/-- The probability that `g` takes the value `o` when the tape is uniform. -/
noncomputable def mass {K O : Type} (g : K → O) (o : O) : ℝ :=
  (Nat.card {k : K // g k = o} : ℝ) / Nat.card K

/-- The total variation distance between the laws of `g` and `h` when the
tape is uniform. -/
noncomputable def distance {K O : Type} [Fintype O] (g h : K → O) : ℝ :=
  (∑ o, |mass g o - mass h o|) / 2

/-- Both errors of the protocol for the predicate `f` are at most `ε`. If
`f x y` is true, the referee misses each secret with probability at most `ε`.
If `f x y` is false, the transcripts for the two secrets have total variation
distance at most `ε`. -/
def Protocol.Errors [Fintype A] [Fintype B] (p : Protocol X Y R A B) (f : X → Y → Bool)
    (ε : ℝ) : Prop :=
  (∀ x y, f x y = true → ∀ s, mass (fun r =>
    decide (p.decode x y (p.alice x s r) (p.bob y r) ≠ s)) true ≤ ε) ∧
  ∀ x y, f x y = false → distance (p.view x y 0) (p.view x y 1) ≤ ε

/-- The protocol is perfect for the predicate `f`. If `f x y` is true, the
referee always finds the secret. If `f x y` is false, every transcript occurs
on equally many tapes for the two secrets. -/
def Protocol.Perfect (p : Protocol X Y R A B) (f : X → Y → Bool) : Prop :=
  (∀ x y, f x y = true → ∀ s r, p.decode x y (p.alice x s r) (p.bob y r) = s) ∧
  ∀ x y, f x y = false → ∀ v : A × B,
    Nat.card {r : R // p.view x y 0 r = v} = Nat.card {r : R // p.view x y 1 r = v}

/-- The tape has `r` fair bits, and the messages of Alice and Bob have at
most `a` and `b` bits. -/
def Protocol.Bits (_p : Protocol X Y R A B) (r a b : ℕ) : Prop :=
  Finite R ∧ Finite A ∧ Finite B ∧
  Nat.card R = 2 ^ r ∧ Nat.card A ≤ 2 ^ a ∧ Nat.card B ≤ 2 ^ b

/-- An input of `n` bits. -/
abbrev Input (n : ℕ) := Fin n → Bool

/-- **Theorem 1 (approximate disclosure).** Every predicate on two inputs of
`n ≥ 1` bits has a protocol with both errors at most `1 / 100` whose messages
have `a` and `b` bits and whose tape has `r` fair bits, where `a + b` and `r`
are at most `2 ^ 54 * n ^ 23`. -/
def ApproximateDisclosure : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ f : Input n → Input n → Bool,
    ∃ (R A B : Type) (_ : Fintype A) (_ : Fintype B)
      (p : Protocol (Input n) (Input n) R A B) (r a b : ℕ),
      p.Errors f (1 / 100) ∧ p.Bits r a b ∧
      a + b ≤ 2 ^ 54 * n ^ 23 ∧ r ≤ 2 ^ 54 * n ^ 23

/-- **Theorem 2 (from constant error to zero error).** A protocol for a
predicate on two inputs of `n` bits with both errors at most `1 / 100`,
messages of `a` and `b` bits and a tape of `r` fair bits gives a perfect
protocol for the same predicate whose messages have at most
`600 (n + 1) (a + b) + 1` bits in total and whose tape has at most
`400 (n + 1) (r + a + b + 1)` fair bits. -/
def ExactFromConstantError : Prop :=
  ∀ (n : ℕ) (f : Input n → Input n → Bool) (R A B : Type) [Fintype A] [Fintype B]
    (p : Protocol (Input n) (Input n) R A B) (r a b : ℕ),
    p.Bits r a b → p.Errors f (1 / 100) →
    ∃ (R' A' B' : Type) (p' : Protocol (Input n) (Input n) R' A' B') (r' a' b' : ℕ),
      p'.Perfect f ∧ p'.Bits r' a' b' ∧
      a' + b' ≤ 600 * (n + 1) * (a + b) + 1 ∧
      r' ≤ 400 * (n + 1) * (r + a + b + 1)

/-- The linear-overhead bound of Theorem 2 for every input length in the paper,
including starting protocols that communicate zero bits. -/
def LinearCostDisclosure : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (f : Input n → Input n → Bool) (R A B : Type)
    [Fintype A] [Fintype B] (p : Protocol (Input n) (Input n) R A B) (r a b : ℕ),
    p.Bits r a b → p.Errors f (1 / 100) →
    ∃ (R' A' B' : Type) (p' : Protocol (Input n) (Input n) R' A' B') (r' a' b' : ℕ),
      p'.Perfect f ∧ p'.Bits r' a' b' ∧
      a' + b' ≤ 1201 * n * (a + b) ∧ r' ≤ 1600 * n * (r + a + b)

/-- **Corollary 3 (perfect disclosure).** Every predicate on two inputs of
`n ≥ 1` bits has a perfect protocol whose messages have `a` and `b` bits and
whose tape has `r` fair bits, where `a + b` and `r` are at most
`2 ^ 66 * n ^ 24`. -/
def PerfectDisclosure : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ f : Input n → Input n → Bool,
    ∃ (R A B : Type) (p : Protocol (Input n) (Input n) R A B) (r a b : ℕ),
      p.Perfect f ∧ p.Bits r a b ∧
      a + b ≤ 2 ^ 66 * n ^ 24 ∧ r ≤ 2 ^ 66 * n ^ 24

end CDS

namespace CDS.Quantum

open Matrix
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder

noncomputable section

/-- Computational basis of a register of `q` qubits. Zero qubits give a
one-dimensional register. -/
abbrev Register (q : ℕ) := Fin (2 ^ q)

abbrev Qubit := Fin 2
abbrev Operator (I : Type) := Matrix I I ℂ

/-- A positive semidefinite matrix of trace one. -/
structure Density (I : Type) [Fintype I] where
  matrix : Operator I
  positive : matrix.PosSemidef
  trace_one : matrix.trace = 1

/-- A completely positive trace-preserving map, specified by Kraus matrices. -/
structure Channel (I O : Type) [Fintype I] [DecidableEq I] [Fintype O] where
  krausCount : ℕ
  kraus : Fin krausCount → Matrix O I ℂ
  complete : ∑ k, (kraus k)ᴴ * kraus k = 1

/-- Action on arbitrary operators, including off-diagonal matrix units. -/
def Channel.action {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]
    (C : Channel I O) (M : Operator I) : Operator O :=
  ∑ k, C.kraus k * M * (C.kraus k)ᴴ

/-- Tensor product of two local channels applied to a joint operator. -/
def Channel.both {I J O P : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype O] [Fintype P]
    (C : Channel I O) (D : Channel J P) (M : Operator (I × J)) : Operator (O × P) :=
  ∑ k, ∑ l, (C.kraus k ⊗ₖ D.kraus l) * M * (C.kraus k ⊗ₖ D.kraus l)ᴴ

/-- Alice receives the secret qubit. Both parties apply their local channels
to one fixed shared state. The referee receives both messages and knows both
classical inputs when choosing the recovery channel. -/
structure Protocol (n : ℕ) where
  aliceShare : ℕ
  bobShare : ℕ
  aliceMessage : ℕ
  bobMessage : ℕ
  shared : Density (Register aliceShare × Register bobShare)
  alice : Input n → Channel (Qubit × Register aliceShare) (Register aliceMessage)
  bob : Input n → Channel (Register bobShare) (Register bobMessage)
  recover : Input n → Input n → Channel (Register aliceMessage × Register bobMessage) Qubit

abbrev Protocol.Messages {n : ℕ} (p : Protocol n) :=
  Register p.aliceMessage × Register p.bobMessage

/-- The state of the two transmitted registers before recovery, extended
linearly to every input operator. -/
def Protocol.message {n : ℕ} (p : Protocol n) (x y : Input n) (M : Operator Qubit) :
    Operator p.Messages :=
  (p.alice x).both (p.bob y)
    (fun i j => M i.1.1 j.1.1 * p.shared.matrix (i.1.2, i.2) (j.1.2, j.2))

def Protocol.recovered {n : ℕ} (p : Protocol n) (x y : Input n) (M : Operator Qubit) :
    Operator Qubit :=
  (p.recover x y).action (p.message x y M)

/-- The replacement channel prepares the same density matrix for every
normalized input. Its linear extension multiplies by the input trace. -/
def replace {I O : Type} [Fintype I] [Fintype O] (σ : Density O) (M : Operator I) :
    Operator O :=
  M.trace • σ.matrix

/-- Apply `F` to the input register and the identity to the reference. -/
def withReference {I O R : Type} (F : Operator I → Operator O)
    (M : Operator (I × R)) : Operator (O × R) :=
  fun i j => F (fun a b => M (a, i.2) (b, j.2)) i.1 j.1

/-- The sum of the singular values, with the raw trace-norm convention. -/
def traceNorm {I : Type} [Fintype I] [DecidableEq I] (M : Operator I) : ℝ :=
  (CFC.abs M).trace.re

/-- The raw diamond distance is at most `ε`: for two channels it suffices to
test all joint density matrices of the input and an arbitrary finite reference. -/
def DiamondBound {I O : Type} [Fintype I] [Fintype O] [DecidableEq O]
    (F G : Operator I → Operator O) (ε : ℝ) : Prop :=
  ∀ (r : ℕ) (ρ : Density (I × Fin r)),
    traceNorm (withReference F ρ.matrix - withReference G ρ.matrix) ≤ ε

/-- On each true pair the recovered channel approximates the identity.
On each false pair the complete message channel approximates a replacement
channel whose state may depend on the pair. -/
def Protocol.Errors {n : ℕ} (p : Protocol n) (f : Input n → Input n → Bool) (ε : ℝ) : Prop :=
  (∀ x y, f x y = true → DiamondBound (p.recovered x y) id ε) ∧
  ∀ x y, f x y = false → ∃ σ : Density p.Messages, DiamondBound (p.message x y) (replace σ) ε

/-- Exact channel equality on all input operators implies equality also on
inputs entangled with any reference. -/
def Protocol.Perfect {n : ℕ} (p : Protocol n) (f : Input n → Input n → Bool) : Prop :=
  (∀ x y, f x y = true → p.recovered x y = id) ∧
  ∀ x y, f x y = false → ∃ σ : Density p.Messages, p.message x y = replace σ

/-- Total qubits in the two messages and both halves of the shared state. -/
def Protocol.cost {n : ℕ} (p : Protocol n) : ℕ :=
  p.aliceMessage + p.bobMessage + p.aliceShare + p.bobShare

namespace Pad

abbrev Key := Bool × Bool

/-- The Pauli pad `X^a Z^b` in the computational basis. -/
def pauli (key : Key) : Operator Qubit :=
  Matrix.of fun out input =>
    if out = (if key.1 then 1 - input else input) then
      if key.2 && input == 1 then -1 else 1
    else 0

def cipher (key : Key) (M : Operator Qubit) : Operator Qubit :=
  pauli key * M * (pauli key)ᴴ

end Pad

/-- Alice and Bob share a uniform classical tape in `R`. Alice also draws two
independent private bits as a Pauli key. She sends the encrypted qubit and one
classical label in `A`. Bob sends one classical label in `B`. -/
structure HybridProtocol (n : ℕ) (R A B : Type) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] where
  alice : Input n → Pad.Key → R → A
  bob : Input n → R → B
  recover : Input n → Input n → Channel ((Qubit × A) × B) Qubit

/-- The referee's entire view, averaged over the independent key and tape.
The label registers are classical basis projectors. -/
def HybridProtocol.message {n : ℕ} {R A B : Type} [Fintype R] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (p : HybridProtocol n R A B) (x y : Input n)
    (M : Operator Qubit) : Operator ((Qubit × A) × B) :=
  ∑ t : Pad.Key × R, (Fintype.card (Pad.Key × R) : ℂ)⁻¹ •
    ((Pad.cipher t.1 M ⊗ₖ Matrix.single (p.alice x t.1 t.2) (p.alice x t.1 t.2) 1) ⊗ₖ
      Matrix.single (p.bob y t.2) (p.bob y t.2) 1)

/-- On each true pair, recovery returns every input operator. On each false
pair, the joint view is a replacement channel, including its classical labels. -/
def HybridProtocol.Perfect {n : ℕ} {R A B : Type} [Fintype R] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (p : HybridProtocol n R A B) (f : Input n → Input n → Bool) : Prop :=
  (∀ x y, f x y = true → ∀ M, (p.recover x y).action (p.message x y M) = M) ∧
  ∀ x y, f x y = false → ∃ σ : Density ((Qubit × A) × B), p.message x y = replace σ

/-- Corollary 4, quantum disclosure. One transmitted qubit suffices with
polynomially many classical message bits and shared fair bits. -/
def PolynomialHybridDisclosure : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ f : Input n → Input n → Bool,
    ∃ (R A B : Type) (_ : Fintype R) (_ : Fintype A) (_ : DecidableEq A)
      (_ : Fintype B) (_ : DecidableEq B) (p : HybridProtocol n R A B) (r a b : ℕ),
      p.Perfect f ∧ Nat.card R = 2^r ∧ Nat.card A ≤ 2^a ∧ Nat.card B ≤ 2^b ∧
        a+b ≤ 2^67 * n^24 ∧ r ≤ 2^67 * n^24

/-- Local Stinespring environment of an operation on Alice's input qubit and share. -/
abbrev AliceRoutingEnv (sent share : ℕ) := Register sent × (Qubit × Register share)

/-- Local Stinespring environment for Bob's operation. Bob sends this register to Alice. -/
abbrev BobRoutingEnv (kept share : ℕ) := Register kept × Register share

/-- A simultaneous routing protocol in local Stinespring form. The parties start with
the purification of `shared`, with Alice holding the purifying register. They each apply
a local isometry. Alice sends its first output to Bob and retains its environment.
Bob keeps its first output and sends its environment to Alice. They also exchange the
classical inputs in the same round. Each decoder acts only on its owner's final registers. -/
structure RoutingProtocol (n : ℕ) where
  aliceShare : ℕ
  bobShare : ℕ
  aliceSent : ℕ
  bobKept : ℕ
  shared : Density (Register aliceShare × Register bobShare)
  alice : Input n → AliceRoutingEnv aliceSent aliceShare →
    Matrix (Register aliceSent) (Qubit × Register aliceShare) ℂ
  alice_isometry : ∀ x, ∑ e, (alice x e)ᴴ * alice x e = 1
  bob : Input n → BobRoutingEnv bobKept bobShare →
    Matrix (Register bobKept) (Register bobShare) ℂ
  bob_isometry : ∀ y, ∑ e, (bob y e)ᴴ * bob y e = 1
  aliceDecode : Input n → Input n → Channel
    ((AliceRoutingEnv aliceSent aliceShare × (Register aliceShare × Register bobShare)) ×
      BobRoutingEnv bobKept bobShare) Qubit
  bobDecode : Input n → Input n → Channel (Register aliceSent × Register bobKept) Qubit

namespace RoutingProtocol

variable {n : ℕ} (p : RoutingProtocol n)

/-- Alice's final registers: her local environment, the purifier and Bob's environment. -/
abbrev AliceEnd := (AliceRoutingEnv p.aliceSent p.aliceShare ×
  (Register p.aliceShare × Register p.bobShare)) × BobRoutingEnv p.bobKept p.bobShare

/-- Bob's block of the joint output isometry for a fixed value of Alice's registers.
The columns of the square root are the amplitudes of the initial shared purification. -/
def block (x y : Input n) (e : p.AliceEnd) :
    Matrix (Register p.aliceSent × Register p.bobKept) Qubit ℂ :=
  (p.alice x e.1.1 ⊗ₖ p.bob y e.2) *
    (show Matrix ((Qubit × Register p.aliceShare) × Register p.bobShare) Qubit ℂ from
      fun z i => if z.1.1 = i then (CFC.sqrt p.shared.matrix) (z.1.2,z.2) e.1.2 else 0)

/-- Alice traces out Bob's two registers and applies her decoder. -/
def aliceOutput (x y : Input n) (M : Operator Qubit) : Operator Qubit :=
  (p.aliceDecode x y).action (fun i j => (p.block x y i * M * (p.block x y j)ᴴ).trace)

/-- Bob traces out Alice's registers and applies his decoder. -/
def bobOutput (x y : Input n) (M : Operator Qubit) : Operator Qubit :=
  (p.bobDecode x y).action (∑ e, p.block x y e * M * (p.block x y e)ᴴ)

/-- On every input pair the designated party recovers the identity channel. -/
def Perfect (f : Input n → Input n → Bool) : Prop :=
  ∀ x y, (if f x y then p.bobOutput x y else p.aliceOutput x y) = id

/-- Total qubits in the purified shared resource and in the two simultaneous messages.
The messages include the two classical inputs and the quantum wires crossing between parties. -/
def cost : ℕ := 2 * (p.aliceShare + p.bobShare) +
  p.aliceSent + (p.bobKept + p.bobShare) + 2*n

end RoutingProtocol

/-- Perfect routing of one qubit for every predicate, using polynomial shared resources
and polynomial simultaneous communication. -/
def PolynomialRouting : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ f : Input n → Input n → Bool,
    ∃ p : RoutingProtocol n, p.Perfect f ∧ p.cost ≤ C*n^24

/-- Bluhm et al.'s four-qubit encoding. The index order is B,C,A,D: Alice keeps A,
sends D to Bob and runs independent routers on B and C. -/
abbrev MeasureWires := Qubit × Qubit × Qubit × Qubit

namespace MeasureCircuit

/-- In a computational basis input column, AB and CD both have the input parity. -/
def encoder : Matrix MeasureWires Qubit ℚ :=
  fun ⟨b,c,a,d⟩ s => if a+b = s ∧ c+d = s then 1/2 else 0

/-- Effect for outcome `s` of measuring one qubit in the computational or Hadamard basis. -/
def basisEffect (hadamard : Bool) (s : Qubit) : Matrix Qubit Qubit ℚ := fun i j =>
  if hadamard then (if i = j ∨ s = 0 then 1/2 else -(1/2))
  else if i = s ∧ j = s then 1 else 0

/-- Each party measures its two qubits in the chosen basis and adds their outcomes modulo two. -/
def parityEffect (hadamard : Bool) (s : Qubit) (i j : Qubit × Qubit) : ℚ :=
  ∑ t : Qubit, basisEffect hadamard t i.1 j.1 * basisEffect hadamard (s-t) i.2 j.2

/-- In the computational basis Alice has AB and Bob has CD. In the Hadamard basis
Alice has AC and Bob has BD. The two parity measurements act on disjoint registers. -/
def jointEffect (h : Bool) (s t : Qubit) : Matrix MeasureWires MeasureWires ℚ :=
  fun ⟨b,c,a,d⟩ ⟨b',c',a',d'⟩ =>
    if h then parityEffect h s (a,c) (a',c') * parityEffect h t (b,d) (b',d')
    else parityEffect h s (a,b) (a',b') * parityEffect h t (c,d) (c',d')

/-- Apply the selected receiver channels to wires B and C, leaving A and D untouched. -/
def route (F G : Operator Qubit → Operator Qubit) (M : Operator MeasureWires) :
    Operator MeasureWires := fun i j =>
  F (fun b b' => G (fun c c' => M (b,c,i.2.2) (b',c',j.2.2)) i.2.1 j.2.1) i.1 j.1

end MeasureCircuit

/-- A simultaneous measurement circuit using two independent routing resources. -/
structure MeasureProtocol (n : ℕ) where
  routeB : RoutingProtocol n
  routeC : RoutingProtocol n

namespace MeasureProtocol

/-- The joint Born weight for Alice's output s and Bob's output t, extended to every
input operator. Both parties know the inputs after the simultaneous exchange. -/
def joint {n : ℕ} (p : MeasureProtocol n) (x y : Input n) (h : Bool)
    (s t : Qubit) (M : Operator Qubit) : ℂ :=
  let V := MeasureCircuit.encoder.map (Rat.castHom ℂ)
  let F := if h then p.routeB.bobOutput x y else p.routeB.aliceOutput x y
  let G := if h then p.routeC.aliceOutput x y else p.routeC.bobOutput x y
  ((MeasureCircuit.route F G (V * M * Vᴴ)) *
    ((MeasureCircuit.jointEffect h s t).map (Rat.castHom ℂ))).trace

/-- Both parties receive the same outcome, distributed as the prescribed measurement.
Equality on all input operators also gives the measurement law with an arbitrary reference. -/
def Perfect {n : ℕ} (p : MeasureProtocol n) (f : Input n → Input n → Bool) : Prop :=
  ∀ x y s t (M : Operator Qubit), p.joint x y (f x y) s t M =
    if s = t then (M * ((MeasureCircuit.basisEffect (f x y) s).map (Rat.castHom ℂ))).trace else 0

/-- Both routing resources and their simultaneous messages, plus the transmitted wire D. -/
def cost {n : ℕ} (p : MeasureProtocol n) := p.routeB.cost + p.routeC.cost + 1

end MeasureProtocol

/-- Corollary 4, perfect distributed measurement in the computational or Hadamard basis. -/
def PolynomialMeasure : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ f : Input n → Input n → Bool,
    ∃ p : MeasureProtocol n, p.Perfect f ∧ p.cost ≤ C*n^24

/-- All three conclusions of Corollary 4. -/
def PolynomialDisclosureAndRouting : Prop :=
  PolynomialHybridDisclosure ∧ PolynomialRouting ∧ PolynomialMeasure

/-- Proposition 5. Every approximate one-qubit CDQS protocol for a predicate
on two `n`-bit inputs admits a perfect protocol with total communication and
shared-state cost at most a universal constant times `(n + 1) (p.cost + 1)`. -/
def ExactFromConstantError : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (f : Input n → Input n → Bool) (p : Protocol n),
    p.Errors f (1 / 100) → ∃ p' : Protocol n,
      p'.Perfect f ∧ p'.cost ≤ C * (n + 1) * (p.cost + 1)


end
end CDS.Quantum
