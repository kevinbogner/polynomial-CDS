module

public import Statement
public import CDS.QuantumAmplify
public import CDS.QuantumPad

@[expose] public section

/-! Restrict a disclosure channel to classical inputs in the computational
basis. The one-dimensional reference recovers its single-system error
bound, and a computational-basis test is a trace-norm contraction. -/

namespace CDS.Quantum.Basis

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker Classical

noncomputable section

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

/-- A computational-basis density matrix. -/
def pure (i : I) : Density I where
  matrix := Matrix.diagonal (Pi.single i (1 : ℂ))
  positive := Matrix.PosSemidef.diagonal (by
    intro j
    by_cases h : j = i <;> simp [h])
  trace_one := by simp

omit [DecidableEq I] in
/-- A reference of dimension one has no effect on a channel's trace-distance bound. -/
theorem on_density {F G : Operator I → Operator O} {ε : ℝ} (h : DiamondBound F G ε)
    (ρ : Density I) : traceNorm (F ρ.matrix - G ρ.matrix) ≤ ε := by
  let unit : Density (Fin 1) := ⟨1, Matrix.PosSemidef.one, by simp⟩
  let joint : Density (I × Fin 1) :=
    ⟨ρ.matrix ⊗ₖ unit.matrix, ρ.positive.kronecker unit.positive, by
      rw [Matrix.trace_kronecker, ρ.trace_one, unit.trace_one, mul_one]⟩
  have eqmat (L : Operator I → Operator O) :
      withReference L joint.matrix = (L ρ.matrix) ⊗ₖ unit.matrix := by
    ext ⟨i,r⟩ ⟨j,s⟩
    have hrs : r=s := Subsingleton.elim _ _
    subst s
    simp [withReference,joint,unit]
  have H := h 1 joint
  rw [eqmat, eqmat, show (F ρ.matrix) ⊗ₖ unit.matrix - (G ρ.matrix) ⊗ₖ unit.matrix =
    (F ρ.matrix - G ρ.matrix) ⊗ₖ unit.matrix by
      ext ⟨i,r⟩ ⟨j,s⟩; simp [sub_mul],
    Coset.traceNorm_eq_matrixTraceNorm, Coset.matrixTraceNorm_kronecker,
    Coset.matrixTraceNorm_density, mul_one] at H
  exact H

theorem diagonal_le (A : Operator I) (i : I) : (A i i).re ≤ traceNorm A := by
  let P := (pure i).matrix
  have hP : ‖P‖ ≤ 1 := by
    change ‖Matrix.diagonal (Pi.single i (1:ℂ))‖ ≤ 1
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun j => by
      by_cases h : j=i <;> simp [h])
  have ht : (Pᴴ * A).trace = A i i := by
    rw [(pure i).positive.isHermitian.eq]
    change (Matrix.diagonal _ * A).trace = _
    simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Pi.single_apply]
  exact (Complex.re_le_norm _).trans (ht ▸ Coset.norm_trace_conjTranspose_mul_le_matrixTraceNorm P A hP)

/-- Every distinct computational basis outcome of a channel close to the
identity has probability at most its raw diamond error. -/
theorem authorized_wrong {F : Operator Qubit → Operator Qubit} {ε : ℝ}
    (h : DiamondBound F id ε) (s t : Qubit) (hst : t ≠ s) :
    (F (pure s).matrix t t).re ≤ ε := by
  have hentry := diagonal_le (F (pure s).matrix - (pure s).matrix) t
  have hzero : (pure s).matrix t t = 0 := by simp [pure, hst]
  simpa only [Matrix.sub_apply, hzero, sub_zero] using hentry.trans (on_density h (pure s))

/-- The basis inputs to a channel close to a replacer give output states
whose trace distance is at most that channel's raw diamond error. -/
theorem forbidden_basis {F : Operator Qubit → Operator O} {σ : Density O} {ε : ℝ}
    (h : DiamondBound F (replace σ) ε) (s t : Qubit) :
    traceNorm (F (pure s).matrix - F (pure t).matrix) / 2 ≤ ε := by
  have hb (i : Qubit) : traceNorm (F (pure i).matrix - σ.matrix) ≤ ε := by
    simpa [replace,(pure i).trace_one] using on_density h (pure i)
  have he : F (pure s).matrix - F (pure t).matrix =
    (F (pure s).matrix - σ.matrix) + -(F (pure t).matrix - σ.matrix) := by abel
  rw [he, Coset.traceNorm_eq_matrixTraceNorm]
  have htriangle := Coset.matrixTraceNorm_add_le (F (pure s).matrix - σ.matrix) (-(F (pure t).matrix - σ.matrix))
  rw [Coset.matrixTraceNorm_neg] at htriangle
  have hs := hb s
  have ht := hb t
  rw [Coset.traceNorm_eq_matrixTraceNorm] at hs ht
  linarith

/-- A Kraus sum with the completeness relation preserves density matrices. -/
def applyKraus {K : Type} [Fintype K] (V : K → Matrix O I ℂ)
    (hV : ∑ k, (V k)ᴴ * V k = 1) (ρ : Density I) : Density O where
  matrix := ∑ k, V k * ρ.matrix * (V k)ᴴ
  positive := Matrix.posSemidef_sum _ (fun k _ => ρ.positive.mul_mul_conjTranspose_same _)
  trace_one := by
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_mul_cycle (V _) ρ.matrix _]
    rw [← Matrix.trace_sum]
    have he : (∑ k, (V k)ᴴ * V k * ρ.matrix) = ρ.matrix := by
      rw [← Matrix.sum_mul, hV, Matrix.one_mul]
    rw [he, ρ.trace_one]

/-- The state after applying a physical channel. -/
def output (C : Channel I O) (ρ : Density I) : Density O := applyKraus C.kraus C.complete ρ

omit [DecidableEq O] in
theorem product_complete {J P : Type} [Fintype J] [DecidableEq J] [Fintype P]
    (C : Channel I O) (D : Channel J P) :
    ∑ kl : Fin C.krausCount × Fin D.krausCount,
      (C.kraus kl.1 ⊗ₖ D.kraus kl.2)ᴴ * (C.kraus kl.1 ⊗ₖ D.kraus kl.2) = 1 := by
  simp only [Fintype.sum_prod_type, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  ext ⟨i,j⟩ ⟨i',j'⟩
  have he := congrFun (congrFun C.complete i) i'
  have hf := congrFun (congrFun D.complete j) j'
  simp only [Matrix.sum_apply] at he hf
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, ← Finset.mul_sum, ← Finset.sum_mul, he, hf]
  by_cases hi : i=i' <;> by_cases hj : j=j' <;> simp [Matrix.one_apply, hi, hj]

/-- The joint message state for a density input to the distributed protocol. -/
def messages {n : ℕ} (p : Protocol n) (x y : Input n) (ρ : Density Qubit) : Density p.Messages :=
  let e := Equiv.prodAssoc Qubit (Register p.aliceShare) (Register p.bobShare)
  let pair : Density ((Qubit × Register p.aliceShare) × Register p.bobShare) :=
    ⟨(ρ.matrix ⊗ₖ p.shared.matrix).submatrix e e, (ρ.positive.kronecker p.shared.positive).submatrix _,
      by
        change (∑ u, (ρ.matrix ⊗ₖ p.shared.matrix) (e u) (e u)) = 1
        rw [e.sum_comp (fun u => (ρ.matrix ⊗ₖ p.shared.matrix) u u)]
        change (ρ.matrix ⊗ₖ p.shared.matrix).trace = 1
        rw [Matrix.trace_kronecker, ρ.trace_one, p.shared.trace_one, mul_one]⟩
  applyKraus (I := (Qubit × Register p.aliceShare) × Register p.bobShare)
    (O := p.Messages) (K := Fin (p.alice x).krausCount × Fin (p.bob y).krausCount)
    (fun kl => (p.alice x).kraus kl.1 ⊗ₖ (p.bob y).kraus kl.2)
    (product_complete (p.alice x) (p.bob y)) pair

theorem messages_matrix {n : ℕ} (p : Protocol n) (x y : Input n) (ρ : Density Qubit) :
    (messages p x y ρ).matrix = p.message x y ρ.matrix := by
  unfold messages applyKraus Protocol.message Channel.both
  exact Fintype.sum_prod_type _

/-- On every forbidden pair, the actual basis message densities of the
starting CDQS instance meet the privacy threshold for the coset amplifier. -/
theorem protocol_basis_private {n : ℕ} {p : Protocol n} {f : Input n → Input n → Bool}
    (h : p.Errors f (1/100)) (x y : Input n) (hn : f x y = false) (s t : Qubit) :
    traceNorm ((messages p x y (pure s)).matrix - (messages p x y (pure t)).matrix)/2 ≤ 1/100 := by
  obtain ⟨σ,hσ⟩ := h.2 x y hn
  simpa only [messages_matrix] using forbidden_basis hσ s t

theorem protocol_basis_correct {n : ℕ} {p : Protocol n} {f : Input n → Input n → Bool}
    (h : p.Errors f (1/100)) (x y : Input n) (hy : f x y = true) (s t : Qubit) (hst : t≠s) :
    ((output (p.recover x y) (messages p x y (pure s))).matrix t t).re ≤ 1/100 := by
  change ((p.recover x y).action (messages p x y (pure s)).matrix t t).re ≤ _
  rw [messages_matrix]
  exact authorized_wrong (h.1 x y hy) s t hst

/-- Classically postprocess the observed string by decoding its coset. -/
def decodeWord {l k : ℕ} (c : GoodCode l k) (v : Fin l → Bit) : Bit :=
  (c.nearest v).1

theorem wrong_implies_far {l k : ℕ} (c : GoodCode l k) (s : Bit) (u : Fin k → Bit)
    (v : Fin l → Bit) (h : decodeWord c v ≠ s) : l ≤ 20 * hammingDist v (c.enc s u) := by
  exact c.nearest_wrong v s u h

/-- Born probability of an error after independent coordinate measurements
and classical decoding, conditional on the encoder randomness. -/
def wordError {l k : ℕ} (c : GoodCode l k) (P : Bit → Bit → ℝ) (s : Bit) (u : Fin k → Bit) : ℝ :=
  ∑ z : Fin l → Bit, if decodeWord c z ≠ s then ∏ i, P (c.enc s u i) (z i) else 0

theorem bit_sum {A : Type} [AddCommMonoid A] (g : Bit → A) :
    ∑ j, g j = g 0 + g 1 := by
  rw [show (Finset.univ : Finset Bit) = {0, 1} by decide]
  simp

theorem independent_correct {l k q : ℕ} (c : GoodCode l k) (hl : l=20*q)
    (P : Bit → Bit → ℝ) (hp : ∀ b j, 0 ≤ P b j) (hn : ∀ b, ∑ j, P b j = 1)
    (he : ∀ b j, j≠b → P b j ≤ 1/100) (s : Bit) (u : Fin k → Bit) :
    wordError c P s u ≤ 1/2^q := by
  let w := c.enc s u
  let W (b j : Bit) : ℝ := if b≠j then 5 else 1
  have hw (b : Bit) : ∑ j, P b j * W b j ≤ (26/25 : ℝ) := by
    have hb := hn b
    rw [bit_sum] at hb ⊢
    rcases bit_cases b with rfl | rfl
    · have h := he 0 1 (by decide)
      norm_num [W] at *
      linarith
    · have h := he 1 0 (by decide)
      norm_num [W] at *
      linarith
  have hwprod (z : Fin l → Bit) : ∏ i, W (w i) (z i) = (5:ℝ)^(hammingDist z w) := by
    simp [W, hammingDist, Finset.prod_ite, ne_comm]
  have hmaj : wordError c P s u * 5^q ≤ ∑ z : Fin l → Bit, ∏ i, (P (w i) (z i) * W (w i) (z i)) := by
    unfold wordError
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro z _
    rw [Finset.prod_mul_distrib, hwprod]
    by_cases hz : decodeWord c z ≠ s
    · rw [ite_eq_left hz]
      have hfar := wrong_implies_far c s u z hz
      have hq : q ≤ hammingDist z w := by dsimp [w]; omega
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hq)
        (Finset.prod_nonneg fun _ _ => hp _ _)
    · rw [ite_eq_right hz, zero_mul]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => hp _ _) (by positivity)
  have hall : (∑ z : Fin l → Bit, ∏ i, (P (w i) (z i) * W (w i) (z i))) ≤ (26/25 : ℝ)^l := by
    rw [← Fintype.prod_sum (fun (i : Fin l) (j : Bit) => P (w i) j * W (w i) j)]
    calc _ ≤ ∏ _ : Fin l, (26/25 : ℝ) := by
              apply Finset.prod_le_prod₀
              · intro i _
                exact Finset.sum_nonneg fun j _ => mul_nonneg (hp _ _) (by simp [W]; positivity)
              · exact fun i _ => hw (w i)
      _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hs := hmaj.trans hall
  have hpow : (26/25:ℝ)^l = ((26/25:ℝ)^20)^q := by rw [hl, pow_mul]
  rw [hpow] at hs
  have hsplit : ((26/25 : ℝ)^20)^q ≤ ((5:ℝ)/2)^q :=
    pow_le_pow_left₀ (by positivity) (by norm_num) q
  rw [div_pow (5:ℝ) 2 q] at hsplit
  have ht := hs.trans hsplit
  rw [le_div_iff₀ (by positivity)] at ht ⊢
  have h5 : 0 < (5:ℝ)^q := by positivity
  apply (mul_le_mul_iff_of_pos_right h5).mp
  simpa only [one_mul, mul_right_comm] using ht

abbrev qb : Bit ≃+* Qubit := (ZMod.finEquiv 2).symm

/-- The probability of a coordinate outcome after applying the specified
physical recovery channel to a basis message. -/
def born (C : Channel I Qubit) (ρ : Bit → Density I) (b j : Bit) : ℝ :=
  ((output C (ρ b)).matrix (qb j) (qb j)).re

theorem born_nonneg (C : Channel I Qubit) (ρ : Bit → Density I) (b j : Bit) :
    0 ≤ born C ρ b j := ((output C (ρ b)).positive.diag_nonneg (i:=qb j)).1

theorem born_total (C : Channel I Qubit) (ρ : Bit → Density I) (b : Bit) :
    ∑ j, born C ρ b j = 1 := by
  have he := congrArg Complex.re (output C (ρ b)).trace_one
  rw [bit_sum]
  unfold born
  rw [map_zero, map_one]
  simpa [Matrix.trace, Matrix.diag] using he

/-- Physical recovery separately on each independently encoded coordinate
followed by the coset decoder has exponentially small probability of error
for each encoder tape and hence also for the uniform tape. -/
theorem protocol_correct_given_word {n l k q : ℕ} {p : Protocol n} {f : Input n → Input n → Bool}
    (h : p.Errors f (1/100)) (x y : Input n) (hy : f x y = true)
    (c : GoodCode l k) (hl : l=20*q) (s : Bit) (u : Fin k → Bit) :
    wordError c (born (p.recover x y) (fun b => messages p x y (pure (qb b)))) s u ≤ 1/2^q :=
  independent_correct c hl _ (born_nonneg _ _) (born_total _ _)
    (fun b j hj => protocol_basis_correct h x y hy (qb b) (qb j) (fun e => hj (qb.injective e))) s u

/-- The effect for recovering the input by `C` and measuring outcome `j`. -/
def effect (C : Channel I Qubit) (j : Bit) : Operator I :=
  ∑ k, (C.kraus k)ᴴ * (pure (qb j)).matrix * C.kraus k

theorem effect_positive (C : Channel I Qubit) (j : Bit) : (effect C j).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => (pure (qb j)).positive.conjTranspose_mul_mul_same _

theorem effect_total (C : Channel I Qubit) : ∑ j : Bit, effect C j = 1 := by
  have hp : ∑ j : Bit, (pure (qb j)).matrix = (1 : Operator Qubit) := by
    rw [bit_sum]
    simp only [map_zero, map_one]
    ext i j
    simp only [Matrix.add_apply]
    fin_cases i <;> fin_cases j <;> norm_num [pure, Matrix.diagonal_apply, Pi.single_apply, Matrix.one_apply]
  unfold effect
  rw [Finset.sum_comm]
  convert C.complete using 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hp, Matrix.mul_one]

theorem effect_trace (C : Channel I Qubit) (M : Operator I) (j : Bit) :
    ((effect C j) * M).trace = C.action M (qb j) (qb j) := by
  have one_k (K : Matrix Qubit I ℂ) : ((Kᴴ * (pure (qb j)).matrix * K) * M).trace =
      (K * M * Kᴴ) (qb j) (qb j) := by
    calc _ = (Kᴴ * ((pure (qb j)).matrix * (K * M))).trace := by simp only [Matrix.mul_assoc]
      _ = ((pure (qb j)).matrix * (K * M * Kᴴ)).trace := by
        rw [Matrix.trace_mul_comm Kᴴ]
        simp only [Matrix.mul_assoc]
      _ = _ := by simp [pure, Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Pi.single_apply]
  simp only [effect, Matrix.sum_mul, Matrix.trace_sum, one_k, Channel.action, Matrix.sum_apply]

theorem effect_born (C : Channel I Qubit) (ρ : Bit → Density I) (b j : Bit) :
    ((effect C j) * (ρ b).matrix).trace = (born C ρ b j : ℂ) := by
  rw [effect_trace]
  change (output C (ρ b)).matrix (qb j) (qb j) = (((output C (ρ b)).matrix (qb j) (qb j)).re : ℂ)
  apply Complex.ext
  · simp
  · simpa using ((output C (ρ b)).positive.diag_nonneg (i:=qb j)).2.symm

/-- The complete product measurement obtained by running the recovery on
every coordinate. -/
def wordEffect (C : Channel I Qubit) {l : ℕ} (z : Fin l → Bit) :
    Operator (Coset.TensorIdx I l) := Coset.tensorMatrix l (fun i => effect C (z i))

theorem wordEffect_positive (C : Channel I Qubit) (l : ℕ) (z : Fin l → Bit) :
    (wordEffect C z).PosSemidef := by
  induction l with
  | zero => exact Matrix.PosSemidef.one
  | succ l ih => exact (effect_positive C _).kronecker (ih (z ∘ Fin.succ))

omit [Fintype I] in
theorem tensor_ones (l : ℕ) :
    Coset.tensorMatrix l (fun _ => (1 : Operator I)) = 1 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change (1:Operator I) ⊗ₖ (Coset.tensorMatrix l _) = 1
    rw [ih, Matrix.one_kronecker_one]
    rfl

theorem wordEffect_total (C : Channel I Qubit) (l : ℕ) : ∑ z : Fin l → Bit, wordEffect C z = 1 := by
  have he := (Coset.tensorMultilinear (I := I) l).map_sum (fun (_ : Fin l) (j : Bit) => effect C j)
  simpa only [Coset.tensorMultilinear_apply, effect_total, tensor_ones, wordEffect] using he.symm

omit [DecidableEq I] in
theorem tensor_trace_pair (l : ℕ) (e m : Fin l → Operator I) :
    (Coset.tensorMatrix l e * Coset.tensorMatrix l m).trace = ∏ i, (e i * m i).trace := by
  induction l with
  | zero =>
    change Matrix.trace ((1 : Operator Unit) * (1 : Operator Unit)) = _
    simp
  | succ l ih =>
    change Matrix.trace (((e 0) ⊗ₖ Coset.tensorMatrix l (e ∘ Fin.succ)) * ((m 0) ⊗ₖ Coset.tensorMatrix l (m ∘ Fin.succ))) = _
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Fin.prod_univ_succ, ih]
    rfl

/-- Joint Born rule for independent copies, proved for the actual tensor
product matrices. -/
theorem wordEffect_born (C : Channel I Qubit) (ρ : Bit → Density I) {l : ℕ} (z w : Fin l → Bit) :
    ((wordEffect C z) * Coset.tensorMatrix l (fun i => (ρ (w i)).matrix)).trace =
      ((∏ i, born C ρ (w i) (z i) : ℝ) : ℂ) := by
  unfold wordEffect
  rw [tensor_trace_pair, Complex.ofReal_prod]
  exact Finset.prod_congr rfl (fun i _ => effect_born C ρ (w i) (z i))

/-- The probability, on the full joint quantum state, of all outcomes for
which the deterministic coset decoder makes an error. -/
def errorProb {l k : ℕ} (C : Channel I Qubit) (c : GoodCode l k) (s : Bit)
    (M : Operator (Coset.TensorIdx I l)) : ℝ :=
  ∑ z : Fin l → Bit, if decodeWord c z ≠ s then ((wordEffect C z * M).trace).re else 0

theorem error_of_word {l k : ℕ} (C : Channel I Qubit) (ρ : Bit → Density I) (c : GoodCode l k)
    (s : Bit) (u : Fin k → Bit) :
    errorProb C c s (Coset.tensorMatrix l (fun i => (ρ (c.enc s u i)).matrix)) =
      wordError c (born C ρ) s u := by
  unfold errorProb wordError
  apply Finset.sum_congr rfl
  intro z _
  simp only [wordEffect_born, Complex.ofReal_re]

theorem error_mix {l k : ℕ} (C : Channel I Qubit) (c : GoodCode l k) (s : Bit)
    {U : Type} [Fintype U] (M : U → Operator (Coset.TensorIdx I l)) :
    errorProb C c s (Coset.mix M) = (Fintype.card U : ℝ)⁻¹ * ∑ u, errorProb C c s (M u) := by
  unfold errorProb Coset.mix
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : decodeWord c z ≠ s
  · simp only [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul,
      Matrix.trace_sum, smul_eq_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
    simp [h]
  · simp [h]

/-- Authorized inputs admit a physically valid tensor-product POVM whose
coset decoder recovers the bit from the same state used in the privacy
theorem. The probability is averaged over the encoder's full uniform tape. -/
theorem protocol_amplified_correct {n l k q : ℕ} {p : Protocol n} {f : Input n → Input n → Bool}
    (h : p.Errors f (1/100)) (x y : Input n) (hy : f x y = true)
    (c : GoodCode l k) (hl : l=20*q) (s : Bit) :
    errorProb (p.recover x y) c s
      (Coset.encodedState c (fun b => messages p x y (pure (qb b))) s).matrix ≤ 1/2^q := by
  change errorProb _ _ _ (Coset.mix _) ≤ _
  rw [error_mix]
  have hc : (0:ℝ) < Fintype.card (Fin k → Bit) := by exact_mod_cast Fintype.card_pos
  rw [← div_eq_inv_mul, div_le_iff₀ hc]
  calc _ ≤ ∑ _ : Fin k → Bit, (1/2^q : ℝ) :=
         Finset.sum_le_sum (fun u _ => (error_of_word (p.recover x y) (fun b => messages p x y (pure (qb b))) c s u).le.trans (protocol_correct_given_word h x y hy c hl s u))
    _ = _ := by simp [mul_comm]

/-- The message state used in the correctness theorem has exponentially
small trace distance between the two secrets on every forbidden input. -/
theorem protocol_amplified_private {n l k q : ℕ} {p : Protocol n} {f : Input n → Input n → Bool}
    (h : p.Errors f (1/100)) (x y : Input n) (hf : f x y = false)
    (c : GoodCode l k) (hl : l=20*q) :
    let ρ (b : Bit) := messages p x y (pure (qb b))
    traceNorm ((Coset.encodedState c ρ 0).matrix - (Coset.encodedState c ρ 1).matrix)/2 ≤ 1/2^q :=
  Coset.amplify_private c hl _ (protocol_basis_private h x y hf _ _)

/-- Kraus operator for a POVM outcome, recording the postprocessed label in
a computational basis state and discarding the measured register. -/
def readKraus {Z : Type} (E : Z → Operator I) (g : Z → Qubit) (z : Z) (r : I) :
    Matrix Qubit I ℂ := fun i j => if i = g z then CFC.sqrt (E z) r j else 0

theorem read_one_complete {Z : Type} (E : Z → Operator I) (g : Z → Qubit) (z : Z)
    (hp : (E z).PosSemidef) :
    ∑ r, (readKraus E g z r)ᴴ * readKraus E g z r = E z := by
  let S := CFC.sqrt (E z)
  have he : Sᴴ * S = E z := by
    rw [((CFC.sqrt_nonneg (E z)).posSemidef).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ hp.nonneg
  rw [← he]
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, readKraus, S,
    apply_ite, ite_mul]

theorem read_complete {Z : Type} [Fintype Z] (E : Z → Operator I) (g : Z → Qubit)
    (hp : ∀ z, (E z).PosSemidef) (hs : ∑ z, E z = 1) :
    ∑ a : Z × I, (readKraus E g a.1 a.2)ᴴ * readKraus E g a.1 a.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simpa only [read_one_complete E g _ (hp _)] using hs

def measure {Z : Type} [Fintype Z] (E : Z → Operator I) (g : Z → Qubit)
    (hp : ∀ z, (E z).PosSemidef) (hs : ∑ z, E z = 1) : Channel I Qubit :=
  Pad.ofKraus (fun a : Z × I => readKraus E g a.1 a.2) (read_complete E g hp hs)

theorem read_one_diag {Z : Type} (E : Z → Operator I) (g : Z → Qubit) (z : Z) (hp : (E z).PosSemidef)
    (M : Operator I) (j : Qubit) :
    ∑ r, (readKraus E g z r * M * (readKraus E g z r)ᴴ) j j =
      if j = g z then ((E z) * M).trace else 0 := by
  by_cases hj : j = g z
  · rw [ite_eq_left hj]
    let S := CFC.sqrt (E z)
    have he : Sᴴ * S = E z := by
      rw [((CFC.sqrt_nonneg (E z)).posSemidef).isHermitian.eq]
      exact CFC.sqrt_mul_sqrt_self _ hp.nonneg
    calc _ = (S * M * Sᴴ).trace := by
               simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
                 readKraus, hj, S]
      _ = _ := by rw [Matrix.trace_mul_cycle, he]
  · simp [readKraus, Matrix.mul_apply, Matrix.conjTranspose_apply, hj]

theorem measure_diag {Z : Type} [Fintype Z] (E : Z → Operator I) (g : Z → Qubit)
    (hp : ∀ z, (E z).PosSemidef) (hs : ∑ z, E z = 1) (M : Operator I) (j : Qubit) :
    (measure E g hp hs).action M j j = ∑ z, if j = g z then ((E z) * M).trace else 0 := by
  rw [measure, Pad.ofKraus_action, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun z _ => read_one_diag E g z (hp z) M j

/-- An actual quantum-to-qubit recovery channel implementing the word POVM
and classical decoding. -/
def decoder {l k : ℕ} (C : Channel I Qubit) (c : GoodCode l k) : Channel (Coset.TensorIdx I l) Qubit :=
  measure (wordEffect C) (fun z => qb (decodeWord c z)) (wordEffect_positive C l) (wordEffect_total C l)

theorem decoder_wrong {l k : ℕ} (C : Channel I Qubit) (c : GoodCode l k)
    (M : Operator (Coset.TensorIdx I l)) {s j : Bit} (hsj : j≠s) :
    ((decoder C c).action M (qb j) (qb j)).re = errorProb C c s M := by
  rw [decoder, measure_diag, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro z _
  have he : (qb j = qb (decodeWord c z)) ↔ decodeWord c z ≠ s := by
    rw [qb.injective.eq_iff]
    rcases bit_cases s with rfl | rfl <;> rcases bit_cases j with rfl | rfl <;>
      rcases bit_cases (decodeWord c z) with hm | hm <;> simp_all
  by_cases hh : decodeWord c z ≠ s <;> simp [he,hh]

theorem register_copies (a l : ℕ) :
    Fintype.card (Coset.TensorIdx (Register a) l) = 2^(l*a) := by
  induction l with
  | zero => change Fintype.card Unit = _; simp
  | succ l ih =>
    change Fintype.card (Register a × Coset.TensorIdx (Register a) l) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, Nat.succ_mul, pow_add, mul_comm]


end
end CDS.Quantum.Basis
