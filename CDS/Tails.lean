module

public import CDS.Replace

@[expose] public section

/-! Averages over a tape of independent parts: an event that depends on the
second part of the tape, the law of a function of both parts, and the tail
bound for the number of independent rare events that occur. The last part
writes `prob E` for the probability of an event `E` under a uniform tape and
gives its rules: complements, independent parts, and lower bounds. -/
noncomputable section

namespace CDS
open scoped BigOperators Classical
open Finset

/-- The probability of an event is the average of its indicator. -/
theorem mass_decide {R : Type} [Fintype R] (E : R → Prop) {hE : DecidablePred E} :
    mass (fun r => decide (E r)) true = 𝔼 r, if E r then (1:ℝ) else 0 := by
  rw [mass_eq_avg]
  apply Finset.expect_congr rfl
  intro r _
  by_cases h : E r <;> simp [h]

theorem avg_ite {R : Type} [Fintype R] [Nonempty R] (E : R → Prop) {hE : DecidablePred E}
    (a b : ℝ) :
    𝔼 r, (if E r then a else b) = b + (a - b) * 𝔼 r, (if E r then (1:ℝ) else 0) := by
  calc 𝔼 r, (if E r then a else b)
      = 𝔼 r, (b + (a - b) * (if E r then (1:ℝ) else 0)) := by
        apply Finset.expect_congr rfl
        intro r _
        by_cases h : E r <;> simp [h]
    _ = 𝔼 _r : R, b + 𝔼 r, (a - b) * (if E r then (1:ℝ) else 0) :=
        Finset.expect_add_distrib _ _ _
    _ = b + (a - b) * 𝔼 r, (if E r then (1:ℝ) else 0) := by
        rw [Fintype.expect_const, Finset.mul_expect]

/-- A bound that holds for every value of the first part of the tape holds
on average. -/
theorem mass_prod_le {U T : Type} [Fintype U] [Nonempty U] [Fintype T] (P : U → T → Prop)
    {hP : ∀ u, DecidablePred (P u)} (b : ℝ)
    (h : ∀ u, mass (fun t => decide (P u t)) true ≤ b) :
    mass (fun t : U × T => decide (P t.1 t.2)) true ≤ b := by
  rw [mass_eq_avg, avg_prod]
  calc _ ≤ 𝔼 _u : U, b := by
        apply Finset.expect_le_expect
        intro u _
        have hu := h u
        rw [mass_eq_avg] at hu
        exact hu
    _ = b := Fintype.expect_const b

/-- The law of a function of both parts of the tape is the average over the
first part. -/
theorem mass_fst {U T O : Type} [Fintype U] [Fintype T] (F : U → T → O) (z : O) :
    mass (fun t : U × T => F t.1 t.2) z = 𝔼 u, mass (F u) z := by
  rw [mass_eq_avg, avg_prod]
  apply Finset.expect_congr rfl
  intro u _
  rw [mass_eq_avg]

/-- The tail bound. If each of the independent events `E i` has probability
at most `ε`, then at least `τ` of them occur with probability at most
`(1 + (λ - 1) ε) ^ |I| / λ ^ τ`, for every `λ ≥ 1`. -/
theorem tail_bound {I R : Type} [Fintype I] [Fintype R] [Nonempty R] (E : I → R → Prop)
    {hE : ∀ i, DecidablePred (E i)} (ε lam : ℝ) (hlam : 1 ≤ lam) (τ : ℕ)
    (h : ∀ i, mass (fun r => decide (E i r)) true ≤ ε) :
    mass (fun ρ : I → R => decide (τ ≤ (univ.filter fun i => E i (ρ i)).card)) true ≤
      (1 + (lam - 1) * ε) ^ Fintype.card I / lam ^ τ := by
  have hlam0 : 0 < lam := lt_of_lt_of_le one_pos hlam
  rw [mass_decide]
  have hprod : ∀ ρ : I → R, ∏ i, (if E i (ρ i) then lam else 1) =
      lam ^ (univ.filter fun i => E i (ρ i)).card := by
    intro ρ
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  calc 𝔼 ρ : I → R, (if τ ≤ (univ.filter fun i => E i (ρ i)).card then (1:ℝ) else 0)
      ≤ 𝔼 ρ : I → R, (∏ i, (if E i (ρ i) then lam else 1)) / lam ^ τ := by
        apply Finset.expect_le_expect
        intro ρ _
        rw [hprod]
        split_ifs with hτ
        · rw [one_le_div (by positivity)]
          exact pow_le_pow_right₀ hlam hτ
        · positivity
    _ = (∏ i, 𝔼 r, (if E i r then lam else 1)) / lam ^ τ := by
        rw [← Finset.expect_div, avg_coord_product (fun i r => if E i r then lam else 1)]
    _ ≤ (∏ _i : I, (1 + (lam - 1) * ε)) / lam ^ τ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply Finset.prod_le_prod₀
        · intro i _
          apply Finset.expect_nonneg
          intro r _
          split_ifs <;> positivity
        · intro i _
          rw [avg_ite]
          have hi := h i
          rw [mass_decide] at hi
          have := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hlam)
          linarith
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

/-- The probability of an event under the uniform tape. -/
def prob {R : Type} (E : R → Prop) : ℝ := mass (fun r => decide (E r)) true

theorem mass_eq_prob {R : Type} (E : R → Prop) {hE : DecidablePred E} :
    mass (fun r => decide (E r)) true = prob E := by
  unfold prob
  congr 1
  funext r
  congr

theorem prob_eq_avg {R : Type} [Fintype R] (E : R → Prop) :
    prob E = 𝔼 r, if E r then (1 : ℝ) else 0 :=
  mass_decide E

theorem prob_nonneg {R : Type} (E : R → Prop) : 0 ≤ prob E :=
  mass_nonneg _ _

theorem prob_mono {R : Type} [Fintype R] {E F : R → Prop} (h : ∀ r, E r → F r) :
    prob E ≤ prob F :=
  mass_mono h

theorem prob_false {R : Type} [Fintype R] : prob (fun _ : R => False) = 0 := by
  rw [prob_eq_avg]
  simp

theorem prob_not {R : Type} [Fintype R] [Nonempty R] (E : R → Prop) :
    prob (fun r => ¬ E r) = 1 - prob E := by
  rw [prob_eq_avg, prob_eq_avg, eq_sub_iff_add_eq, ← Finset.expect_add_distrib]
  refine (Finset.expect_congr rfl fun r _ => ?_).trans (Fintype.expect_const (1 : ℝ))
  by_cases h : E r <;> simp [h]

/-- Independent events all occur with the product of their probabilities. -/
theorem prob_forall {I R : Type} [Fintype I] [Fintype R] (E : I → R → Prop) :
    prob (fun ρ : I → R => ∀ i, E i (ρ i)) = ∏ i, prob (E i) := by
  have key : ∏ i, prob (E i) = 𝔼 ρ : I → R, ∏ i, (if E i (ρ i) then (1 : ℝ) else 0) := by
    rw [avg_coord_product (fun i r => if E i r then (1 : ℝ) else 0)]
    exact Finset.prod_congr rfl fun i _ => prob_eq_avg (E i)
  rw [key, prob_eq_avg]
  apply Finset.expect_congr rfl
  intro ρ _
  by_cases h : ∀ i, E i (ρ i)
  · rw [ite_eq_left h]
    exact (Finset.prod_eq_one fun i _ => ite_eq_left (h i)).symm
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

/-- An event of the part of the tape that the first component names has the
probability of the event. -/
theorem prob_pick {J Ω : Type} [Fintype J] [Nonempty J] [Fintype Ω] [Nonempty Ω]
    (F : Ω → Prop) : prob (fun τ : J × (J → Ω) => F (τ.2 τ.1)) = prob F := by
  rw [prob_eq_avg, prob_eq_avg, avg_prod]
  refine (Finset.expect_congr rfl fun j _ => ?_).trans (Fintype.expect_const _)
  refine (Finset.expect_congr rfl fun ω _ => ?_).trans
    (avg_coord j (fun ω₀ => if F ω₀ then (1 : ℝ) else 0))
  by_cases h : F (ω j) <;> simp [h]

/-- A lower bound that holds for every value of the first part of the tape
holds on average. -/
theorem le_prob_pair {U T : Type} [Fintype U] [Nonempty U] [Fintype T] (Q : U × T → Prop)
    (b : ℝ) (h : ∀ u, b ≤ prob (fun v => Q (u, v))) : b ≤ prob Q := by
  rw [prob_eq_avg, avg_prod]
  refine le_trans (le_of_eq (Fintype.expect_const b).symm)
    (Finset.expect_le_expect fun u _ => ?_)
  have hu := h u
  rw [prob_eq_avg] at hu
  exact hu

/-- An event that occurs for some tape has probability at least one over the
number of tapes. -/
theorem le_prob_of_exists {R : Type} [Fintype R] (E : R → Prop) (h : ∃ r, E r) :
    1 / (Fintype.card R : ℝ) ≤ prob E := by
  obtain ⟨r₀, hr₀⟩ := h
  rw [prob_eq_avg, Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun r => if E r then (1 : ℝ) else 0) (fun r _ => ?_) (Finset.mem_univ r₀))
  · simp [hr₀]
  · split_ifs <;> norm_num

end CDS
