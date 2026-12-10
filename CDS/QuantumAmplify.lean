module

public import Statement
public import CDS.Amplify
public import CDS.QuantumCosetNorm

@[expose] public section

/-! Privacy amplification of two quantum message states with a binary code.
Expanding a tensor product relative to the zero-bit state leaves a signed
term for each subset of coordinates. The two averages agree on every small
subset. The trace norm of a remaining term decays with its number of factors
of the difference of the two states. -/

namespace CDS.Quantum.Coset

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical Kronecker

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem traceNorm_eq_matrixTraceNorm (A : Operator I) : traceNorm A = matrixTraceNorm A := rfl

theorem matrixTraceNorm_density (ρ : Density I) : matrixTraceNorm ρ.matrix = 1 := by
  change (CFC.abs ρ.matrix).trace.re = 1
  rw [CFC.abs_of_nonneg _ ρ.positive.nonneg, ρ.trace_one]
  rfl

theorem matrixTraceNorm_neg (a : Operator I) : matrixTraceNorm (-a) = matrixTraceNorm a := by
  simpa using matrixTraceNorm_smul (-1 : ℂ) a

theorem matrixTraceNorm_sub_le (a b : Operator I) :
    matrixTraceNorm (a-b) ≤ matrixTraceNorm a + matrixTraceNorm b := by
  simpa only [sub_eq_add_neg, matrixTraceNorm_neg] using matrixTraceNorm_add_le a (-b)

theorem matrixTraceNorm_sum_le {J : Type} (s : Finset J) (A : J → Operator I) :
    matrixTraceNorm (∑ j ∈ s, A j) ≤ ∑ j ∈ s, matrixTraceNorm (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (matrixTraceNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Uniform average of finite matrices. -/
def mix {J : Type} [Fintype J] (A : J → Operator I) : Operator I :=
  ((Fintype.card J : ℂ)⁻¹) • ∑ j, A j

theorem matrixTraceNorm_mix_le {J : Type} [Fintype J] [Nonempty J] (A : J → Operator I)
    (b : ℝ) (h : ∀ j, matrixTraceNorm (A j) ≤ b) : matrixTraceNorm (mix A) ≤ b := by
  rw [mix, matrixTraceNorm_smul, norm_inv, Complex.norm_natCast]
  have hcard : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  rw [← div_eq_inv_mul, div_le_iff₀ hcard]
  calc matrixTraceNorm (∑ j, A j) ≤ ∑ j, matrixTraceNorm (A j) := matrixTraceNorm_sum_le _ _
    _ ≤ ∑ _ : J, b := Finset.sum_le_sum fun j _ => h j
    _ = b * Fintype.card J := by simp [mul_comm]

omit [Fintype I] [DecidableEq I] in
theorem mix_sum {J T : Type} [Fintype J] [Fintype T] (A : J → T → Operator I) :
    mix (fun j => ∑ t, A j t) = ∑ t, mix (fun j => A j t) := by
  unfold mix
  rw [Finset.sum_comm, Finset.smul_sum]

variable {l k : ℕ}

/-- The referee's full state when each coordinate is encoded independently. -/
def encoded (c : GoodCode l k) (ρ : Bit → Density I) (s : Bit) : Operator (TensorIdx I l) :=
  mix (fun u => tensorMatrix l (fun i => (ρ (c.enc s u i)).matrix))

/-- The summand corresponding to coordinates in which the expansion uses the difference. -/
def term (ρ : Bit → Density I) (w : Fin l → Bit) (S : Finset (Fin l)) : Operator (TensorIdx I l) :=
  tensorMatrix l (S.piecewise (fun i => (ρ (w i)).matrix - (ρ 0).matrix) (fun _ => (ρ 0).matrix))

omit [DecidableEq I] in
theorem expand (ρ : Bit → Density I) (w : Fin l → Bit) :
    tensorMatrix l (fun i => (ρ (w i)).matrix) = ∑ S, term ρ w S := by
  let d (i : Fin l) := (ρ (w i)).matrix - (ρ 0).matrix
  let m (_ : Fin l) := (ρ 0).matrix
  have he : (d + m) = (fun i => (ρ (w i)).matrix) := by funext i; simp [d,m]
  simpa only [tensorMultilinear_apply, he, term, d, m] using (tensorMultilinear l).map_add_univ d m

omit [DecidableEq I] in
theorem small_sets_cancel (c : GoodCode l k) (ρ : Bit → Density I) (S : Finset (Fin l))
    (hS : 10 * S.card ≤ l) :
    mix (fun u => term ρ (c.enc 0 u) S) = mix (fun u => term ρ (c.enc 1 u) S) := by
  obtain ⟨e, he⟩ := c.hidden S hS
  unfold mix
  congr 1
  apply Fintype.sum_equiv e
  intro u
  unfold term
  congr 1
  funext i
  by_cases hi : i ∈ S
  · simp [hi, he u i hi]
  · simp [hi]

theorem term_bound (ρ : Bit → Density I) (w : Fin l → Bit) (S : Finset (Fin l))
    (hρ : matrixTraceNorm ((ρ 1).matrix - (ρ 0).matrix) ≤ 1 / 50) :
    matrixTraceNorm (term ρ w S) ≤ (1 / 50 : ℝ) ^ S.card := by
  unfold term
  rw [matrixTraceNorm_tensorMatrix]
  calc _ ≤ ∏ i : Fin l, if i ∈ S then (1/50 : ℝ) else 1 := by
         apply Finset.prod_le_prod₀
         · intro i _
           exact matrixTraceNorm_nonneg _
         · intro i _
           by_cases hi : i ∈ S
           · simp only [Finset.piecewise, hi, ↓reduceIte]
             rcases bit_cases (w i) with h | h
             · simp [h]
             · simpa only [h] using hρ
           · simp [hi, matrixTraceNorm_density]
    _ = _ := by
      rw [← prod_split S (fun _ => (1/50 : ℝ)) (fun _ => (1:ℝ))]
      simp

private theorem large_set_tail {q : ℕ} (hl : l = 20 * q) :
    (∑ S : Finset (Fin l), if 10 * S.card ≤ l then 0 else 2 * (1 / 50 : ℝ) ^ S.card) ≤
      2 / 2 ^ q := by
  calc _ = (∑ S : Finset (Fin l), if 10 * S.card ≤ l then 0 else 2 * (1 / 50 : ℝ) ^ S.card) := rfl
    _ ≤ ∑ S : Finset (Fin l), (1 / 5 : ℝ) ^ S.card * (2 * (1 / 10) ^ (2 * q)) := by
        apply Finset.sum_le_sum
        intro S _
        by_cases hS' : 10 * S.card ≤ l
        · simp only [hS', ↓reduceIte]
          positivity
        · simp only [hS', ↓reduceIte]
          have hlt : 2 * q ≤ S.card := by omega
          have h50 : (1 / 50 : ℝ) ^ S.card = (1 / 5) ^ S.card * (1 / 10) ^ S.card := by
            rw [← mul_pow]
            norm_num
          have h10 : (1 / 10 : ℝ) ^ S.card ≤ (1 / 10) ^ (2 * q) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
          have h5 : (0 : ℝ) ≤ (1 / 5) ^ S.card := by positivity
          rw [h50]
          calc 2 * ((1 / 5 : ℝ) ^ S.card * (1 / 10) ^ S.card)
              = (1 / 5) ^ S.card * (2 * (1 / 10) ^ S.card) := by ring
            _ ≤ (1 / 5) ^ S.card * (2 * (1 / 10) ^ (2 * q)) :=
                mul_le_mul_of_nonneg_left (by linarith) h5
    _ = (6 / 5 : ℝ) ^ l * (2 * (1 / 10) ^ (2 * q)) := by
        rw [← Finset.sum_mul]
        congr 1
        have hbin := Fintype.sum_pow_mul_eq_add_pow (Fin l) (1 / 5 : ℝ) 1
        simp only [one_pow, mul_one, Fintype.card_fin] at hbin
        rw [hbin]
        norm_num
    _ ≤ 2 / 2 ^ q := by
        rw [hl]
        have h1 : (6 / 5 : ℝ) ^ (20 * q) * (2 * (1 / 10) ^ (2 * q)) =
            2 * ((6 / 5) ^ 20 * (1 / 10) ^ 2) ^ q := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
          ring
        rw [h1]
        have h2 : ((6 / 5 : ℝ) ^ 20 * (1 / 10) ^ 2) ≤ 1 / 2 := by norm_num
        have h3 : ((6 / 5 : ℝ) ^ 20 * (1 / 10) ^ 2) ^ q ≤ (1 / 2) ^ q :=
          pow_le_pow_left₀ (by positivity) h2 q
        calc 2 * ((6 / 5 : ℝ) ^ 20 * (1 / 10) ^ 2) ^ q ≤ 2 * (1 / 2) ^ q := by linarith
          _ = 2 / 2 ^ q := by
              rw [one_div, inv_pow]
              ring

/-- If the one-copy trace distance is at most one percent, the full quantum
transcripts for the two encoded bits have trace distance at most two to the
minus `q`. This includes arbitrary noncommuting states. -/
theorem amplify_private (c : GoodCode l k) {q : ℕ} (hl : l = 20*q) (ρ : Bit → Density I)
    (hρ : traceNorm ((ρ 1).matrix - (ρ 0).matrix) / 2 ≤ 1/100) :
    traceNorm (encoded c ρ 0 - encoded c ρ 1) / 2 ≤ 1 / 2^q := by
  have hd : matrixTraceNorm ((ρ 1).matrix - (ρ 0).matrix) ≤ 1/50 := by
    rw [traceNorm_eq_matrixTraceNorm] at hρ
    linarith
  let a (s : Bit) (S : Finset (Fin l)) := mix (fun u => term ρ (c.enc s u) S)
  have he (s : Bit) : encoded c ρ s = ∑ S, a s S := by
    unfold encoded
    simp_rw [expand]
    exact mix_sum _
  have hb (s : Bit) (S : Finset (Fin l)) : matrixTraceNorm (a s S) ≤ (1/50 : ℝ)^S.card :=
    matrixTraceNorm_mix_le _ _ (fun u => term_bound ρ (c.enc s u) S hd)
  have hh : matrixTraceNorm (encoded c ρ 0 - encoded c ρ 1) ≤ 2/2^q := by
    rw [he, he, ← Finset.sum_sub_distrib]
    apply (matrixTraceNorm_sum_le _ _).trans
    apply le_trans _ (large_set_tail hl)
    apply Finset.sum_le_sum
    intro S _
    by_cases h : 10*S.card ≤ l
    · have hsmall : a 0 S = a 1 S := small_sets_cancel c ρ S h
      simp [h, hsmall]
    · rw [ite_eq_right h]
      exact (matrixTraceNorm_sub_le _ _).trans (by linarith [hb 0 S, hb 1 S])
  rw [traceNorm_eq_matrixTraceNorm, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact hh.trans_eq (by ring)

omit [DecidableEq I] in
/-- Tensor products of states are states, also for the empty word. -/
theorem tensor_density (j : ℕ) (v : Fin j → Density I) :
    (tensorMatrix j (fun i => (v i).matrix)).PosSemidef ∧
      (tensorMatrix j (fun i => (v i).matrix)).trace = 1 := by
  induction j with
  | zero =>
    change (1 : Operator Unit).PosSemidef ∧ (1 : Operator Unit).trace = 1
    exact ⟨Matrix.PosSemidef.one, by simp⟩
  | succ j ih =>
    obtain ⟨hp, ht⟩ := ih (fun i => v i.succ)
    exact ⟨(v 0).positive.kronecker hp, by
      change ((v 0).matrix ⊗ₖ tensorMatrix j (fun i => (v i.succ).matrix)).trace = 1
      rw [Matrix.trace_kronecker, (v 0).trace_one, ht, mul_one]⟩

/-- The state averaged over the encoder's classical tape is normalized and positive. -/
def encodedState (c : GoodCode l k) (ρ : Bit → Density I) (s : Bit) : Density (TensorIdx I l) where
  matrix := encoded c ρ s
  positive := by
    unfold encoded mix
    exact (Matrix.posSemidef_sum _ fun u _ => (tensor_density l (fun i => ρ (c.enc s u i))).1).smul
      (by positivity)
  trace_one := by
    unfold encoded mix
    rw [Matrix.trace_smul, Matrix.trace_sum]
    simp_rw [(tensor_density l (fun i => ρ (c.enc s _ i))).2]
    simp

/-- At the length used for exact repair, there is a single code that gives
the stated privacy bound for every pair of quantum states on every finite
message space. -/
theorem exists_nested_amplifier (n : ℕ) :
    ∃ c : Code.NestedCode (200*(n+1)) (100*(n+1)),
      ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : Bit → Density I),
      traceNorm ((ρ 1).matrix - (ρ 0).matrix) / 2 ≤ 1 / 100 →
      traceNorm ((encodedState c.toGoodCode ρ 0).matrix - (encodedState c.toGoodCode ρ 1).matrix) / 2 ≤
        1 / 2 ^ (10*(n+1)) := by
  obtain ⟨c⟩ := Code.exists_nested (t := 20*(n+1)) (by omega)
  rw [show 10 * (20 * (n + 1)) = 200*(n+1) by ring,
    show 5 * (20 * (n + 1)) = 100*(n+1) by ring] at c
  exact ⟨c, fun _ _ _ ρ hρ => amplify_private c.toGoodCode (by ring) ρ hρ⟩

theorem exists_amplifier (n : ℕ) :
    ∃ c : GoodCode (200*(n+1)) (100*(n+1)),
      ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : Bit → Density I),
      traceNorm ((ρ 1).matrix - (ρ 0).matrix) / 2 ≤ 1 / 100 →
      traceNorm ((encodedState c ρ 0).matrix - (encodedState c ρ 1).matrix) / 2 ≤
        1 / 2 ^ (10*(n+1)) := by
  obtain ⟨c,h⟩ := exists_nested_amplifier n
  exact ⟨c.toGoodCode,h⟩

/-- The Walsh character of a bit. -/
def sign (x : Bit) : ℝ := if x = 0 then 1 else -1

theorem sign_add (x y : Bit) : sign (x+y) = sign x * sign y := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl
  · norm_num [sign]
  · norm_num [sign]
  · norm_num [sign]
  · rw [show (1:Bit)+1=0 by decide]
    norm_num [sign]

/-- Averaging a Walsh character over a uniform coset gives zero unless the
linear part of the character vanishes identically; in that case just the
phase of the coset representative remains. -/
theorem coset_character {U : Type} [AddCommGroup U] [Fintype U]
    (L : U →+ Bit) (b : Bit) :
    ((Fintype.card U : ℝ)⁻¹) * ∑ u, sign (L u+b) =
      if ∀ u, L u = 0 then sign b else 0 := by
  by_cases h : ∀ u, L u = 0
  · simp [h, Fintype.card_ne_zero]
  · rw [ite_eq_right h]
    obtain ⟨t, ht⟩ := not_forall.mp h
    have h1 : L t = 1 := (bit_cases (L t)).resolve_left ht
    have he : (∑ u, sign (L u+b)) = ∑ u, -(sign (L u+b)) := by
      apply Fintype.sum_equiv (Equiv.addRight t)
      intro u
      change sign (L u+b) = -sign (L (u+t)+b)
      rw [map_add, h1, add_right_comm, sign_add (L u+b) 1]
      norm_num [sign]
    rw [Finset.sum_neg_distrib] at he
    have hz : (∑ u, sign (L u+b)) = 0 := by linarith
    simp [hz]

end
end CDS.Quantum.Coset
