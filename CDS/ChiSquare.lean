module

public import CDS.Averages

@[expose] public section

/-! Inequalities for the two errors of the cycle protocol. The first bounds
the distance of two laws by the second moment of their ratio. The second is
the estimate `(1 + x) ^ n (1 - n x) ≤ 1`. It gives `(1 - 1 / N) ^ N ≤ 1 / 2`
for the correctness error and `(1 + x) ^ n ≤ 1 / (1 - n x)` for the privacy
error. -/
noncomputable section

namespace CDS
open scoped BigOperators
open Finset

/-- If `q1 = Λ q0` for two laws `q0` and `q1`, the square of their
`ℓ¹` distance is at most the second moment of `Λ` under `q0` minus one. -/
theorem chi_square {O : Type} [Fintype O] (q0 q1 Λ : O → ℝ) (h0 : ∀ o, 0 ≤ q0 o)
    (hs0 : ∑ o, q0 o = 1) (hs1 : ∑ o, q1 o = 1) (h1 : ∀ o, q1 o = Λ o * q0 o) :
    (∑ o, |q0 o - q1 o|) ^ 2 ≤ ∑ o, q0 o * Λ o ^ 2 - 1 := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset O)
    (r := fun o => |q0 o - q1 o|) (f := q0) (g := fun o => q0 o * (1 - Λ o) ^ 2)
    (fun o _ => h0 o) (fun o _ => mul_nonneg (h0 o) (sq_nonneg _))
    (fun o _ => by
      rw [sq_abs, h1 o]
      exact le_of_eq (by ring))
  rw [hs0, one_mul] at hcs
  refine hcs.trans (le_of_eq ?_)
  have hsum : ∑ o, Λ o * q0 o = 1 := by
    rw [← hs1]
    exact Finset.sum_congr rfl fun o _ => (h1 o).symm
  calc ∑ o, q0 o * (1 - Λ o) ^ 2
      = ∑ o, (q0 o - 2 * (Λ o * q0 o) + q0 o * Λ o ^ 2) :=
        Finset.sum_congr rfl fun o _ => by ring
    _ = ∑ o, q0 o - 2 * ∑ o, Λ o * q0 o + ∑ o, q0 o * Λ o ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ∑ o, q0 o * Λ o ^ 2 - 1 := by
        rw [hs0, hsum]
        ring

theorem pow_mul_le_one (x : ℝ) (hx : -1 ≤ x) (n : ℕ) : (1 + x) ^ n * (1 - n * x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : 0 ≤ (1 + x) ^ n := pow_nonneg (by linarith) n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hstep : (1 + x) * (1 - ((n + 1 : ℕ) : ℝ) * x) ≤ 1 - n * x := by
      push_cast
      nlinarith [mul_nonneg hn (sq_nonneg x), sq_nonneg x]
    calc (1 + x) ^ (n + 1) * (1 - ((n + 1 : ℕ) : ℝ) * x)
        = (1 + x) ^ n * ((1 + x) * (1 - ((n + 1 : ℕ) : ℝ) * x)) := by ring
      _ ≤ (1 + x) ^ n * (1 - n * x) := mul_le_mul_of_nonneg_left hstep h0
      _ ≤ 1 := ih

/-- `(1 - 1 / N) ^ N ≤ 1 / 2`. -/
theorem pow_le_half (N : ℕ) (hN : 1 ≤ N) : (1 - 1 / (N : ℝ)) ^ N ≤ 1 / 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : (-1 : ℝ) ≤ -(1 / (N : ℝ)) := by
    rw [neg_le_neg_iff, div_le_one hN0]
    exact hN1
  have h := pow_mul_le_one (-(1 / (N : ℝ))) hx N
  have h2 : (1 : ℝ) - N * -(1 / (N : ℝ)) = 2 := by
    field_simp
    ring
  rw [h2, ← sub_eq_add_neg] at h
  linarith

/-- `(1 + x) ^ n ≤ 1 / (1 - n x)` if `n x < 1`. -/
theorem pow_le_inv (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (h : (n : ℝ) * x < 1) :
    (1 + x) ^ n ≤ 1 / (1 - n * x) := by
  have hpos : 0 < 1 - (n : ℝ) * x := by linarith
  rw [le_div_iff₀ hpos]
  exact pow_mul_le_one x (by linarith) n

end CDS
