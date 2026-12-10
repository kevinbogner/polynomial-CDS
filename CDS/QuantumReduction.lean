import CDS.QuantumHiddenProtocol
import CDS.QuantumComplementConsequences

/-! Proposition 5. First amplify the classical basis secret and repair its
privacy. After lifting to a qubit secret, pass to the complementary CDQS,
whose correctness is now exact. A second basis restriction and repair keeps
that correctness exact. Lift once more and complement back to the original
predicate. All four register sizes are charged at every step. -/

namespace CDS.Quantum.Reduction

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

/-- Alice encodes a classical bit by preparing its computational-basis state
and then applying her original qubit encoder. -/
def restrictBit {n : ℕ} (p : Protocol n) : Parallel.BitProtocol n where
  aliceShare := p.aliceShare
  bobShare := p.bobShare
  aliceMessage := p.aliceMessage
  bobMessage := p.bobMessage
  shared := p.shared
  alice x s := ⟨(p.alice x).krausCount, Parallel.aliceKraus (p.alice x) s,
    Parallel.alice_complete (p.alice x) s⟩
  bob := p.bob
  recover := p.recover

theorem restrict_message {n : ℕ} (p : Protocol n) (x y : Input n) (s : Bit) :
    (restrictBit p).message x y s = p.message x y (Basis.pure (Basis.qb s)).matrix :=
  Parallel.single_joint p x y s

theorem restrict_correct {n : ℕ} (p : Protocol n) (x y : Input n) (h : p.recovered x y = id) :
    Pad.BitCorrect (restrictBit p) x y 0 := by
  intro s j hj
  change (((p.recover x y).action ((restrictBit p).message x y s)) _ _).re ≤ 0
  rw [restrict_message]
  change ((p.recovered x y (Basis.pure (Basis.qb s)).matrix) (Basis.qb j) (Basis.qb j)).re ≤ 0
  rw [h]
  have hjs : Basis.qb j ≠ Basis.qb s := fun e => hj (Basis.qb.injective e)
  simp [Basis.pure, hjs]

theorem restrict_private {n : ℕ} (p : Protocol n) (x y : Input n) {δ : ℝ}
    (h : ∃ σ, DiamondBound (p.message x y) (replace σ) δ) :
    traceNorm ((restrictBit p).message x y 0 - (restrictBit p).message x y 1) / 2 ≤ δ := by
  obtain ⟨σ,hs⟩ := h
  rw [restrict_message, restrict_message]
  exact Basis.forbidden_basis hs _ _

private def smallError (n : ℕ) : ℝ := 1 / 2 ^ (10*(n+1))

private theorem thresholds (n : ℕ) :
    (((2^n : ℕ) : ℝ) - 1) * smallError n ≤ 1 ∧
    (((2^n : ℕ) : ℝ) - 1) * (2 * Real.sqrt (4 * smallError n)) ≤ 1 := by
  let B : ℝ := 2 ^ (5*(n+1))
  let T : ℝ := 2 ^ n
  have hb : 0 < B := by dsimp [B]; positivity
  have ht : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hBT : 4*T ≤ B := by
    calc
      4*T = (2 : ℝ) ^ (n+2) := by simp [T, pow_add]; ring
      _ ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
  have he : smallError n = 1 / B^2 := by
    rw [smallError, show 10*(n+1) = (5*(n+1))*2 by omega, pow_mul]
  have hs : Real.sqrt (4 * smallError n) = 2/B := by
    rw [he, show 4 * (1/B^2) = (2/B)^2 by ring, Real.sqrt_sq (by positivity)]
  have he' : (↑(2 ^ n : ℕ) : ℝ) = T := by simp [T]
  rw [hs, he, he']
  constructor
  · rw [mul_one_div, div_le_one (by positivity)]
    nlinarith [sq_nonneg (B-1)]
  · rw [show (T-1)*(2*(2/B)) = (4*(T-1))/B by ring, div_le_one hb]
    linarith

private theorem total_cost (n p a b q m c r z : ℕ)
    (ca : a = 200*(n+1)*p) (cb : b ≤ 32*(a+n+1)) (cq : q = 2*b+1)
    (cm : m ≤ 4*q+1) (cc : c ≤ 32*(m+n+1)) (cr : r = 2*c+1) (cz : z ≤ 4*r+1) :
    z ≤ 20000000*(n+1)*(p+1) := by
  let T := (n+1)*(p+1)
  have ht : n+1 ≤ T := Nat.le_mul_of_pos_right (n+1) (Nat.succ_pos p)
  have hprod : (n+1)*p ≤ T := Nat.mul_le_mul_left _ (Nat.le_succ p)
  rw [Nat.mul_assoc] at ca ⊢
  change z ≤ 20000000*T
  omega

/-- Every approximate CDQS protocol with constant raw diamond error gives a
perfect CDQS protocol for the same predicate at linear overhead in the
classical input size. -/
theorem proposition_five : ExactFromConstantError := by
  refine ⟨20000000, by norm_num, ?_⟩
  intro n _ f p hp
  obtain ⟨a,ha,ca⟩ := Parallel.exists_amplified p f hp
  let ε := smallError n
  have hε : 0 ≤ ε := by dsimp [ε,smallError]; positivity
  obtain ⟨h₁,h₂⟩ := thresholds n
  obtain ⟨b,hb,hb',cb⟩ := Hidden.repair a f ε ha h₁
  let q := Pad.liftBit b
  let m := Complement.mirror q (Complement.decoder q)
  let g := fun x y => !(f x y)
  have yes (x y : Input n) (h : g x y = true) : Pad.BitCorrect (restrictBit m) x y 0 := by
    have hf : f x y = false := by simpa [g] using h
    obtain ⟨σ,hσ⟩ := Pad.liftBit_private b x y (hb' x y hf)
    exact restrict_correct m x y (Complement.decoded_private q x y σ hσ)
  have no (x y : Input n) (h : g x y = false) :
      traceNorm ((restrictBit m).message x y 0 - (restrictBit m).message x y 1) / 2 ≤
        2*Real.sqrt (4*ε) := by
    have hf : f x y = true := by simpa [g] using h
    exact restrict_private m x y (Complement.mirror_privacy q x y (4*ε) (by positivity)
      (Pad.liftBit_correct b x y (hb x y hf)))
  obtain ⟨c,hc,hc',cc⟩ := Hidden.repair_asymmetric (restrictBit m) g 0 _ yes no h₂
  let r := Pad.liftBit c
  have hr : r.Perfect g := ⟨fun x y h => Pad.liftBit_exact c x y (hc x y h),
    fun x y h => Pad.liftBit_private c x y (hc' x y h)⟩
  refine ⟨Complement.mirror r (Complement.decoder r), ?_, ?_⟩
  · simpa only [g, Bool.not_not] using Complement.mirror_perfect r hr
  · have cq : q.cost = 2*b.cost+1 := Pad.liftBit_cost b
    have cm : m.cost ≤ 4*q.cost+1 := Complement.mirror_cost q (Complement.decoder q)
    have cbit : (restrictBit m).cost = m.cost := rfl
    have cr : r.cost = 2*c.cost+1 := Pad.liftBit_cost c
    have cfinal := Complement.mirror_cost r (Complement.decoder r)
    rw [cbit] at cc
    exact total_cost n p.cost a.cost b.cost q.cost m.cost c.cost r.cost _ ca cb cq cm cc cr cfinal

end
end CDS.Quantum.Reduction
