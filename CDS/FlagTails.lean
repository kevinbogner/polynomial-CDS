module

public import CDS.Tails

@[expose] public section

/-! Numerical Chernoff bounds for coordinate decoding failures and independent
privacy flags with probability at most one percent. -/

noncomputable section
namespace CDS

open Finset
open scoped BigOperators Classical

private theorem exp_block (a : ℝ) (ha : 0 ≤ a) (k : ℕ)
    (h : a^5 * (68/25 : ℝ)^k ≤ 1) : a ≤ Real.exp (-((k : ℝ)/5)) := by
  have he : Real.exp 1 ≤ 68/25 := by linarith [Real.exp_one_lt_d9]
  have hp : Real.exp (k : ℝ) ≤ (68/25 : ℝ)^k := by
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (Real.exp_pos 1).le he k
  have hf : (Real.exp ((k : ℝ)/5))^5 = Real.exp (k : ℝ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  apply le_of_pow_le_pow_left₀ (n := 5) (by decide) zero_le_one
  rw [mul_pow, hf, one_pow]
  exact (mul_le_mul_of_nonneg_left hp (pow_nonneg ha _)).trans h

theorem correct_tail_exp (q : ℕ) :
    (1+(5-1)*(1/100 : ℝ))^(20*q) / 5^q ≤ Real.exp (-(20*q : ℕ)/25) := by
  have h := exp_block ((1+(5-1)*(1/100 : ℝ))^20/5) (by positivity) 4 (by norm_num)
  have hp := pow_le_pow_left₀ (by positivity) h q
  rw [div_pow, ← pow_mul, ← Real.exp_nat_mul] at hp
  convert hp using 2
  push_cast
  ring

theorem private_tail_exp (q : ℕ) :
    (11/10 : ℝ)^(20*q) / 11^(2*q) ≤ Real.exp (-7*(20*q : ℕ)/50) := by
  have h := exp_block ((11/10 : ℝ)^20/11^2) (by positivity) 14 (by norm_num)
  have hp := pow_le_pow_left₀ (by positivity) h q
  rw [div_pow, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul] at hp
  convert hp using 2
  push_cast
  ring

/-- Sum of the probabilities of the independent flag sets with more than a tenth
of the coordinates flagged. Multiply a set's probability by 11 per flagged
coordinate and sum the resulting product weights. -/
theorem flagged_tail {l q : ℕ} (hl : l = 20*q) (δ : ℝ) (hδ : 0 ≤ δ) (hd : δ ≤ 1/100) :
    (∑ S : Finset (Fin l), if 10*S.card ≤ l then 0 else
      δ^S.card * (1-δ)^Sᶜ.card) ≤ Real.exp (-7*(l : ℝ)/50) := by
  have hm : 0 ≤ 1-δ := by linarith
  calc
    _ ≤ ∑ S : Finset (Fin l), ((11*δ)^S.card * (1-δ)^Sᶜ.card) / 11^(2*q) := by
      apply Finset.sum_le_sum
      intro S _
      split_ifs with hs
      · positivity
      · rw [le_div_iff₀ (by positivity), mul_pow]
        have hpow : (11 : ℝ)^(2*q) ≤ 11^S.card :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc
          _ = 11^(2*q) * (δ^S.card * (1-δ)^Sᶜ.card) := by ring
          _ ≤ 11^S.card * (δ^S.card * (1-δ)^Sᶜ.card) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = _ := by ring
    _ = (11*δ + (1-δ))^l / 11^(2*q) := by
      rw [← Finset.sum_div]
      simp only [Finset.card_compl]
      rw [Fintype.sum_pow_mul_eq_add_pow, Fintype.card_fin]
    _ ≤ (11/10 : ℝ)^l / 11^(2*q) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ _ := hl ▸ private_tail_exp q

theorem exp_correct_le_dyadic (q : ℕ) :
    Real.exp (-(20*q : ℕ)/25) ≤ 1/2^q := by
  have h : Real.exp (-(4/5 : ℝ)) ≤ 1/2 := by
    rw [Real.exp_neg, ← one_div, one_div_le_one_div (Real.exp_pos _) (by norm_num)]
    rw [← Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.log_two_lt_d9]
  have hp := pow_le_pow_left₀ (Real.exp_pos _).le h q
  rw [← Real.exp_nat_mul, one_div_pow] at hp
  convert hp using 2
  push_cast
  ring

theorem exp_private_le_dyadic (q : ℕ) :
    Real.exp (-7*(20*q : ℕ)/50) ≤ 1/2^q := by
  refine le_trans (Real.exp_le_exp.mpr ?_) (exp_correct_le_dyadic q)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) q]

end CDS
