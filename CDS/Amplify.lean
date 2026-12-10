module

public import CDS.Nearest
public import CDS.FlagTails
public import CDS.Variation

@[expose] public section

/-! Amplification. The senders run `l` independent copies of a protocol, and
copy `i` carries position `i` of a codeword for the secret. The referee
decodes each copy and returns the coset bit of a nearest codeword. At base
error at most `1 / 100`, the correctness error falls to `exp(-.04 l)` and
the privacy error to `exp(-.14 l)`. For `l = 20 q` both are at most `2 ^ (-q)`. -/
noncomputable section

namespace CDS
open scoped BigOperators Classical
open Finset

variable {X Y R A B : Type} {l k : ℕ}

/-- The amplified protocol. Its tape holds the uniform bits of the code and
one tape of the protocol for each copy. -/
def Protocol.amplify (p : Protocol X Y R A B) (c : GoodCode l k) :
    Protocol X Y ((Fin k → Bit) × (Fin l → R)) (Fin l → A) (Fin l → B) where
  alice x s t i := p.alice x (c.enc s t.1 i) (t.2 i)
  bob y t i := p.bob y (t.2 i)
  decode x y α β :=
    (c.nearest (fun i => p.decode x y (α i) (β i))).1

/-- If the referee of the amplified protocol errs, at least a twentieth of
the copies were decoded wrongly. -/
theorem Protocol.amplify_decode (p : Protocol X Y R A B) (c : GoodCode l k) (x : X) (y : Y)
    (s : Bit) (u : Fin k → Bit) (ρ : Fin l → R)
    (h : (p.amplify c).decode x y ((p.amplify c).alice x s (u, ρ))
      ((p.amplify c).bob y (u, ρ)) ≠ s) :
    l ≤ 20 * hammingDist (fun i => p.decode x y (p.alice x (c.enc s u i) (ρ i)) (p.bob y (ρ i)))
      (c.enc s u) := by
  exact c.nearest_wrong _ s u h

theorem hammingDist_le_card (d w : Fin l → Bit) (P : Fin l → Prop) {hP : DecidablePred P}
    (h : ∀ i, d i ≠ w i → P i) : hammingDist d w ≤ (univ.filter P).card := by
  unfold hammingDist
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, h i hi.2⟩

/-- Independent coordinate failures give the correctness bound of Section 4.1. -/
theorem Protocol.amplify_correct_exp [Fintype R] [Nonempty R] (p : Protocol X Y R A B) {q : ℕ}
    (c : GoodCode l k) (hl : l = 20 * q) (x : X) (y : Y) (s : Bit)
    (h : ∀ b, mass (fun r => decide (p.decode x y (p.alice x b r) (p.bob y r) ≠ b)) true ≤
      1 / 100) :
    mass (fun t => decide ((p.amplify c).decode x y ((p.amplify c).alice x s t)
      ((p.amplify c).bob y t) ≠ s)) true ≤ Real.exp (-(l : ℝ)/25) := by
  have key := mass_prod_le (U := Fin k → Bit) (T := Fin l → R) _ _
    (fun u => tail_bound _ (1 / 100) 5 (by norm_num) q (fun i => h (c.enc s u i)))
  refine le_trans (le_trans (mass_mono ?_) key) ?_
  · rintro ⟨u, ρ⟩ herr
    have hdec := p.amplify_decode c x y s u ρ herr
    dsimp only
    refine le_trans ?_ (hammingDist_le_card
      (fun i => p.decode x y (p.alice x (c.enc s u i) (ρ i)) (p.bob y (ρ i))) (c.enc s u) _
      (fun i hi => hi))
    omega
  · rw [Fintype.card_fin, hl]
    exact correct_tail_exp q

/-- The correctness error of the amplified protocol. -/
theorem Protocol.amplify_correct [Fintype R] [Nonempty R] (p : Protocol X Y R A B) {q : ℕ}
    (c : GoodCode l k) (hl : l = 20 * q) (x : X) (y : Y) (s : Bit)
    (h : ∀ b, mass (fun r => decide (p.decode x y (p.alice x b r) (p.bob y r) ≠ b)) true ≤
      1 / 100) :
    mass (fun t => decide ((p.amplify c).decode x y ((p.amplify c).alice x s t)
      ((p.amplify c).bob y t) ≠ s)) true ≤ 1 / 2 ^ q := by
  exact (p.amplify_correct_exp c hl x y s h).trans (hl ▸ exp_correct_le_dyadic q)

theorem prod_split (S : Finset (Fin l)) (a b : Fin l → ℝ) :
    (∏ i ∈ S, a i) * ∏ i ∈ Sᶜ, b i = ∏ i, if i ∈ S then a i else b i := by
  rw [← Finset.prod_mul_prod_compl S (fun i => if i ∈ S then a i else b i)]
  congr 1
  · exact Finset.prod_congr rfl (fun i hi => by simp [hi])
  · exact Finset.prod_congr rfl (fun i hi => by simp [Finset.mem_compl.mp hi])

/-- Expand the two laws over the possible sets of flagged coordinates.
Sets of size at most `l/10` cancel. If each residual law has mass at
most `d` and the common part has mass at most `m₀`, a fixed set `S`
contributes at most twice its product weight to the unhalved distance. -/
theorem code_flag_sets {O : Type} [Fintype O] (c : GoodCode l k) (m₀ d : ℝ)
    (m : O → ℝ) (e : Bit → O → ℝ) (hm0 : ∀ o, 0 ≤ m o) (he0 : ∀ b o, 0 ≤ e b o)
    (hm1 : ∑ o, m o ≤ m₀) (he1 : ∀ b, ∑ o, e b o ≤ d) :
    ∑ z : Fin l → O, |𝔼 u, ∏ i, (e (c.enc 0 u i) (z i) + m (z i)) -
      𝔼 u, ∏ i, (e (c.enc 1 u i) (z i) + m (z i))| ≤
      ∑ S : Finset (Fin l), (if 10 * S.card ≤ l then 0 else 2 * (d ^ S.card * m₀ ^ Sᶜ.card)) := by
  have hexp : ∀ (s : Bit) (z : Fin l → O), 𝔼 u, ∏ i, (e (c.enc s u i) (z i) + m (z i)) =
      ∑ S : Finset (Fin l), (𝔼 u, ∏ i ∈ S, e (c.enc s u i) (z i)) * ∏ i ∈ Sᶜ, m (z i) := by
    intro s z
    calc 𝔼 u, ∏ i, (e (c.enc s u i) (z i) + m (z i))
        = 𝔼 u, ∑ S : Finset (Fin l), (∏ i ∈ S, e (c.enc s u i) (z i)) * ∏ i ∈ Sᶜ, m (z i) := by
          apply Finset.expect_congr rfl
          intro u _
          exact Fintype.prod_add _ _
      _ = ∑ S : Finset (Fin l), 𝔼 u, (∏ i ∈ S, e (c.enc s u i) (z i)) * ∏ i ∈ Sᶜ, m (z i) :=
          Finset.expect_sum_comm _ _ _
      _ = _ := by
          apply Finset.sum_congr rfl
          intro S _
          exact (Finset.expect_mul _ _ _).symm
  have hsmall : ∀ (S : Finset (Fin l)) (z : Fin l → O), 10 * S.card ≤ l →
      𝔼 u, ∏ i ∈ S, e (c.enc 0 u i) (z i) = 𝔼 u, ∏ i ∈ S, e (c.enc 1 u i) (z i) := by
    intro S z hS
    obtain ⟨φ, hφ⟩ := c.hidden S hS
    apply Fintype.expect_equiv φ
    intro u
    apply Finset.prod_congr rfl
    intro i hi
    rw [hφ u i hi]
  have hT0 : ∀ (s : Bit) (S : Finset (Fin l)) (z : Fin l → O),
      0 ≤ 𝔼 u, ∏ i ∈ S, e (c.enc s u i) (z i) := fun s S z =>
    Finset.expect_nonneg fun u _ => Finset.prod_nonneg fun i _ => he0 _ _
  have hM0 : ∀ (S : Finset (Fin l)) (z : Fin l → O), 0 ≤ ∏ i ∈ Sᶜ, m (z i) := fun S z =>
    Finset.prod_nonneg fun i _ => hm0 _
  have hS : ∀ (s : Bit) (S : Finset (Fin l)),
      ∑ z : Fin l → O, (𝔼 u, ∏ i ∈ S, e (c.enc s u i) (z i)) * ∏ i ∈ Sᶜ, m (z i) ≤
        (d ^ S.card * m₀ ^ Sᶜ.card) := by
    intro s S
    calc ∑ z : Fin l → O, (𝔼 u, ∏ i ∈ S, e (c.enc s u i) (z i)) * ∏ i ∈ Sᶜ, m (z i)
        = ∑ z : Fin l → O, 𝔼 u, ∏ i, (if i ∈ S then e (c.enc s u i) (z i) else m (z i)) := by
          apply Finset.sum_congr rfl
          intro z _
          rw [Finset.expect_mul]
          apply Finset.expect_congr rfl
          intro u _
          exact prod_split S _ _
      _ = 𝔼 u, ∑ z : Fin l → O, ∏ i, (if i ∈ S then e (c.enc s u i) (z i) else m (z i)) :=
          (Finset.expect_sum_comm _ _ _).symm
      _ = 𝔼 u, ∏ i, ∑ o, (if i ∈ S then e (c.enc s u i) o else m o) := by
          apply Finset.expect_congr rfl
          intro u _
          exact (Fintype.prod_sum (fun i o => if i ∈ S then e (c.enc s u i) o else m o)).symm
      _ ≤ 𝔼 _u : Fin k → Bit, ∏ i : Fin l, (if i ∈ S then d else m₀) := by
          apply Finset.expect_le_expect
          intro u _
          apply Finset.prod_le_prod₀
          · intro i _
            apply Finset.sum_nonneg
            intro o _
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceIte]
              exact he0 _ _
            · simp only [hi, ↓reduceIte]
              exact hm0 _
          · intro i _
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceIte]
              exact he1 _
            · simp only [hi, ↓reduceIte]
              exact hm1
      _ = (d ^ S.card * m₀ ^ Sᶜ.card) := by
          rw [Fintype.expect_const, ← prod_split S (fun _ => d) (fun _ => m₀),
            Finset.prod_const, Finset.prod_const]
  calc ∑ z : Fin l → O, |𝔼 u, ∏ i, (e (c.enc 0 u i) (z i) + m (z i)) -
        𝔼 u, ∏ i, (e (c.enc 1 u i) (z i) + m (z i))|
      ≤ ∑ z : Fin l → O, ∑ S : Finset (Fin l), (if 10 * S.card ≤ l then 0 else
          ((𝔼 u, ∏ i ∈ S, e (c.enc 0 u i) (z i)) + 𝔼 u, ∏ i ∈ S, e (c.enc 1 u i) (z i)) *
            ∏ i ∈ Sᶜ, m (z i)) := by
        apply Finset.sum_le_sum
        intro z _
        rw [hexp 0 z, hexp 1 z, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
        by_cases hS' : 10 * S.card ≤ l
        · simp only [hS', ↓reduceIte]
          rw [hsmall S z hS', sub_self, abs_zero]
        · simp only [hS', ↓reduceIte]
          rw [← sub_mul, abs_mul, abs_of_nonneg (hM0 S z)]
          apply mul_le_mul_of_nonneg_right _ (hM0 S z)
          have h0 := hT0 0 S z
          have h1 := hT0 1 S z
          exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = ∑ S : Finset (Fin l), ∑ z : Fin l → O, (if 10 * S.card ≤ l then 0 else
          ((𝔼 u, ∏ i ∈ S, e (c.enc 0 u i) (z i)) + 𝔼 u, ∏ i ∈ S, e (c.enc 1 u i) (z i)) *
            ∏ i ∈ Sᶜ, m (z i)) := Finset.sum_comm
    _ ≤ ∑ S : Finset (Fin l), (if 10 * S.card ≤ l then 0 else 2 * (d ^ S.card * m₀ ^ Sᶜ.card)) := by
        apply Finset.sum_le_sum
        intro S _
        by_cases hS' : 10 * S.card ≤ l
        · simp [hS']
        · simp only [hS', ↓reduceIte]
          calc ∑ z : Fin l → O, ((𝔼 u, ∏ i ∈ S, e (c.enc 0 u i) (z i)) +
                𝔼 u, ∏ i ∈ S, e (c.enc 1 u i) (z i)) * ∏ i ∈ Sᶜ, m (z i)
              = ∑ z : Fin l → O, (𝔼 u, ∏ i ∈ S, e (c.enc 0 u i) (z i)) * ∏ i ∈ Sᶜ, m (z i) +
                ∑ z : Fin l → O, (𝔼 u, ∏ i ∈ S, e (c.enc 1 u i) (z i)) * ∏ i ∈ Sᶜ, m (z i) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro z _
                ring
            _ ≤ (d ^ S.card * m₀ ^ Sᶜ.card) + (d ^ S.card * m₀ ^ Sᶜ.card) := add_le_add (hS 0 S) (hS 1 S)
            _ = 2 * (d ^ S.card * m₀ ^ Sᶜ.card) := by ring

/-- The core of the privacy bound. Each of the two laws on `O` is a common
part `m` plus an excess `e b` of total weight at most `1 / 50`. The product
of the laws along a codeword expands over the sets `S` of positions that take
the excess. On a small set the two codeword laws agree, so only large sets
contribute, and their total weight is small. -/
theorem code_mix_core {O : Type} [Fintype O] {q : ℕ} (c : GoodCode l k) (hl : l = 20 * q)
    (m : O → ℝ) (e : Bit → O → ℝ) (hm0 : ∀ o, 0 ≤ m o) (he0 : ∀ b o, 0 ≤ e b o)
    (hm1 : ∑ o, m o ≤ 1) (he1 : ∀ b, ∑ o, e b o ≤ 1 / 50) :
    ∑ z : Fin l → O, |𝔼 u, ∏ i, (e (c.enc 0 u i) (z i) + m (z i)) -
      𝔼 u, ∏ i, (e (c.enc 1 u i) (z i) + m (z i))| ≤ 2 / 2 ^ q := by
  have hsets := code_flag_sets c 1 (1/50) m e hm0 he0 hm1 he1
  simp only [one_pow, mul_one] at hsets
  calc _ ≤ _ := hsets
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

/-- Two laws on `O` at total variation distance at most `1 / 100`: their
products along the codewords for `0` and for `1`, averaged over the uniform
bits of the code, are at total variation distance at most `exp(-.14 l)`. -/
theorem code_mix_distance_exp {O : Type} [Fintype O] {q : ℕ} (c : GoodCode l k) (hl : l = 20 * q)
    (μ : Bit → O → ℝ) (hμ0 : ∀ b o, 0 ≤ μ b o) (hμ1 : ∀ b, ∑ o, μ b o = 1)
    (hd : ∑ o, |μ 0 o - μ 1 o| ≤ 1 / 50) :
    ∑ z : Fin l → O, |𝔼 u, ∏ i, μ (c.enc 0 u i) (z i) - 𝔼 u, ∏ i, μ (c.enc 1 u i) (z i)| ≤
      2 * Real.exp (-7*(l : ℝ)/50) := by
  let m := fun o => min (μ 0 o) (μ 1 o)
  let d := 1 - ∑ o, m o
  have residual (b : Bit) : ∑ o, (μ b o - m o) = d := by
    rw [Finset.sum_sub_distrib, hμ1]
  have residual_nonneg (b : Bit) (o : O) : 0 ≤ μ b o - m o := by
    rcases bit_cases b with rfl | rfl
    · exact sub_nonneg.mpr (min_le_left _ _)
    · exact sub_nonneg.mpr (min_le_right _ _)
  have overlap (o : O) : |μ 0 o - μ 1 o| = (μ 0 o-m o)+(μ 1 o-m o) := by
    dsimp [m]
    rcases le_total (μ 0 o) (μ 1 o) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [overlap] at hd
  rw [Finset.sum_add_distrib, residual, residual] at hd
  have hd0 : 0 ≤ d := (residual 0) ▸ Finset.sum_nonneg (fun o _ => residual_nonneg 0 o)
  have hsets := code_flag_sets c (1-d) d m (fun b o => μ b o-m o)
    (fun o => le_min (hμ0 0 o) (hμ0 1 o)) residual_nonneg
    (by dsimp only [d]; linarith) (fun b => (residual b).le)
  simp only [sub_add_cancel] at hsets
  refine hsets.trans ?_
  calc
    _ = 2 * ∑ S : Finset (Fin l), (if 10 * S.card ≤ l then 0 else
        d^S.card * (1-d)^Sᶜ.card) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      split_ifs <;> simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (flagged_tail hl d hd0 (by linarith)) (by norm_num)

/-- Two laws on `O` at total variation distance at most `1 / 100`: their
products along the codewords for `0` and for `1`, averaged over the uniform
bits of the code, are at total variation distance at most `2 ^ (-q)`. -/
theorem code_mix_distance {O : Type} [Fintype O] {q : ℕ} (c : GoodCode l k) (hl : l = 20 * q)
    (μ : Bit → O → ℝ) (hμ0 : ∀ b o, 0 ≤ μ b o) (hμ1 : ∀ b, ∑ o, μ b o = 1)
    (hd : ∑ o, |μ 0 o - μ 1 o| ≤ 1 / 50) :
    ∑ z : Fin l → O, |𝔼 u, ∏ i, μ (c.enc 0 u i) (z i) - 𝔼 u, ∏ i, μ (c.enc 1 u i) (z i)| ≤
      2 / 2 ^ q := by
  refine (code_mix_distance_exp c hl μ hμ0 hμ1 hd).trans ?_
  rw [hl, div_eq_mul_one_div (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (exp_private_le_dyadic q) (by norm_num)

/-- Independent flags give the privacy bound of Section 4.1 for the full transcript. -/
theorem Protocol.amplify_private_exp [Fintype R] [Nonempty R] [Fintype A] [Fintype B]
    (p : Protocol X Y R A B) {q : ℕ} (c : GoodCode l k) (hl : l = 20 * q) (x : X) (y : Y)
    (h : distance (p.view x y 0) (p.view x y 1) ≤ 1 / 100) :
    distance ((p.amplify c).view x y 0) ((p.amplify c).view x y 1) ≤ Real.exp (-7*(l : ℝ)/50) := by
  have hmass : ∀ (s : Bit) (z : Fin l → A × B),
      mass (fun t : (Fin k → Bit) × (Fin l → R) =>
        fun i => p.view x y (c.enc s t.1 i) (t.2 i)) z =
        𝔼 u, ∏ i, mass (p.view x y (c.enc s u i)) (z i) := by
    intro s z
    refine (mass_fst (fun (u : Fin k → Bit) (ρ : Fin l → R) =>
      fun i => p.view x y (c.enc s u i) (ρ i)) z).trans ?_
    apply Finset.expect_congr rfl
    intro u _
    exact mass_pi (fun i r => p.view x y (c.enc s u i) r) z
  have hd : ∑ o, |mass (p.view x y 0) o - mass (p.view x y 1) o| ≤ 1 / 50 := by
    unfold distance at h
    linarith
  have hmix := code_mix_distance_exp c hl (fun b o => mass (p.view x y b) o)
    (fun b o => mass_nonneg _ _) (fun b => sum_mass _) hd
  have hmap := distance_map
    (fun w : Fin l → A × B => ((fun i => (w i).1, fun i => (w i).2) : (Fin l → A) × (Fin l → B)))
    (fun t : (Fin k → Bit) × (Fin l → R) => fun i => p.view x y (c.enc 0 t.1 i) (t.2 i))
    (fun t : (Fin k → Bit) × (Fin l → R) => fun i => p.view x y (c.enc 1 t.1 i) (t.2 i))
  refine le_trans hmap ?_
  unfold distance
  simp only [hmass]
  refine (div_le_div_of_nonneg_right hmix (by norm_num)).trans (le_of_eq ?_)
  ring

/-- The privacy error of the amplified protocol. -/
theorem Protocol.amplify_private [Fintype R] [Nonempty R] [Fintype A] [Fintype B]
    (p : Protocol X Y R A B) {q : ℕ} (c : GoodCode l k) (hl : l = 20 * q) (x : X) (y : Y)
    (h : distance (p.view x y 0) (p.view x y 1) ≤ 1 / 100) :
    distance ((p.amplify c).view x y 0) ((p.amplify c).view x y 1) ≤ 1 / 2 ^ q := by
  exact (p.amplify_private_exp c hl x y h).trans (hl ▸ exp_private_le_dyadic q)

end CDS
