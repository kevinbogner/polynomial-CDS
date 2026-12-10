module

public import CDS.Fibers

@[expose] public section

/-! Mapping finite transcripts can only decrease total variation. Evaluating
two transcript functions on the same tape bounds their distance by the chance
that they differ. The flag proof applies these facts to the complete message pair. -/
noncomputable section

namespace CDS
open scoped BigOperators Classical
open Finset

theorem mass_sum {R A : Type} [Fintype R] (f : R → A) (v : A) :
    mass f v = (∑ r, if f r = v then (1:ℝ) else 0) / Nat.card R := by
  change (count f v : ℝ) / _ = _
  rw [count_sum]
  push_cast
  rfl

theorem mass_map {R A B : Type} [Fintype R] [Fintype A] (g : A → B) (f : R → A) (b : B) :
    mass (fun r => g (f r)) b = ∑ a, mass f a * (if g a = b then 1 else 0) := by
  simp_rw [mass_sum, div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro r _
  symm
  rw [sum_eq_single (f r)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem distance_map {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
    (g : A → B) (f f' : R → A) :
    distance (fun r => g (f r)) (fun r => g (f' r)) ≤ distance f f' := by
  unfold distance
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp_rw [mass_map, ← sum_sub_distrib, ← sub_mul]
  calc
    _ ≤ ∑ b, ∑ a, |(mass f a - mass f' a) * (if g a = b then 1 else 0)| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = _ := by rw [sum_comm]; simp [mul_ite, apply_ite abs]

theorem distance_comm {R A : Type} [Fintype A] (f g : R → A) :
    distance f g = distance g f := by simp [distance, abs_sub_comm]

theorem distance_triangle {R A : Type} [Fintype A] (f g h : R → A) :
    distance f h ≤ distance f g + distance g h := by
  unfold distance
  rw [← add_div, ← sum_add_distrib]
  gcongr with a
  exact abs_sub_le _ _ _

theorem distance_couple {R A : Type} [Fintype R] [Fintype A] (f g : R → A) :
    distance f g ≤ mass (fun r => decide (f r ≠ g r)) true := by
  rw [distance_eq_excess]
  change (excess f g : ℝ) / _ ≤ (count _ _ : ℝ) / _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  rw [count_sum]
  unfold excess
  calc
    _ ≤ ∑ a, ∑ r, if f r = a ∧ f r ≠ g r then 1 else 0 := by
      apply sum_le_sum
      intro a _
      rw [count_sum, count_sum, Nat.sub_le_iff_le_add, ← sum_add_distrib]
      apply sum_le_sum
      intro r _
      split_ifs <;> grind
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      by_cases h : f r = g r <;> simp [h]

end CDS
