module

public import CDS.Variation

@[expose] public section

/-! Uniform averages turn a finite channel into sums of atom probabilities.
Coordinates of a uniform table are independent, and one coordinate alone is
uniform. -/
noncomputable section

namespace CDS
open scoped BigOperators Classical
open Finset

theorem avg_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    𝔼 t, f t = 𝔼 a, 𝔼 b, f (a,b) := by
  simpa only [univ_product_univ] using expect_product (univ : Finset A) (univ : Finset B) f

theorem avg_coord {I X : Type} [Fintype I] [Fintype X] [Nonempty X] (i : I) (f : X → ℝ) :
    𝔼 t : I → X, f (t i) = 𝔼 x, f x := by
  let e := Equiv.funSplitAt i X
  rw [Fintype.expect_equiv e (fun t => f (t i)) (fun t => f t.1) (fun _ => rfl), avg_prod]
  simp only [Fintype.expect_const]

theorem avg_coord_product {I X : Type} [Fintype I] [Fintype X] (f : I → X → ℝ) :
    𝔼 t : I → X, ∏ i, f i (t i) = ∏ i, 𝔼 x, f i x := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow, prod_div_distrib,
    prod_const, card_univ, Fintype.prod_sum]

theorem mass_nonneg {R X : Type} (f : R → X) (x : X) : 0 ≤ mass f x := by
  unfold mass
  positivity

theorem sum_mass {R X : Type} [Fintype R] [Nonempty R] [Fintype X] (f : R → X) :
    ∑ x, mass f x = 1 := by
  change (∑ x, (count f x : ℝ) / Nat.card R) = 1
  rw [← sum_div, ← Nat.cast_sum, total_count, div_self (by exact_mod_cast Nat.card_pos.ne')]

theorem mass_eq_avg {R X : Type} [Fintype R] (f : R → X) (x : X) :
    mass f x = 𝔼 r, if f r = x then (1:ℝ) else 0 := by
  rw [mass_sum, Fintype.expect_eq_sum_div_card, Nat.card_eq_fintype_card]

theorem mass_pi {I K O : Type} [Fintype I] [Fintype K] (W : I → K → O) (z : I → O) :
    mass (fun t : I → K => fun i => W i (t i)) z = ∏ i, mass (W i) (z i) := by
  let e : {t : I → K // (fun i => W i (t i)) = z} ≃ ((i : I) → {k : K // W i k = z i}) := {
    toFun := fun t i => ⟨t.val i,congrFun t.property i⟩
    invFun := fun a => ⟨fun i => (a i).val,funext (fun i => (a i).property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  unfold mass
  rw [Nat.card_congr e, Nat.card_pi, Nat.card_fun, Nat.cast_prod, Nat.cast_pow, prod_div_distrib]
  simp [Nat.card_eq_fintype_card]

end CDS
