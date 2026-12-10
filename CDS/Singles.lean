module

public import CDS.Cube

@[expose] public section

/-! The step with the entries on the diagonal of the table. For a set `s` of
exactly `T` positions it is the product of the diagonal entries of `s`. On the
table shifted by an address this product is the monomial of `s` plus terms
with fewer address bits, so the step lowers the degree from `T` to `T - 1`. -/

namespace CDS
namespace Retrieval
open Finset

variable {α : Type} [DecidableEq α]

/-- The product of the diagonal entries of `s` if `s` has `T` elements. -/
def singles (T : ℕ) (s : Finset α) (Y : Tab α) : ZMod 2 :=
  if s.card = T then ∏ p ∈ s, entry Y p p else 0

theorem singles_step {T : ℕ} (hT : 1 ≤ T) : IsStep T (T - 1) (singles (α := α) T) := by
  intro s hs Y a ha
  unfold singles
  by_cases hsT : s.card = T
  · simp only [hsT, ite_true]
    have expand : ∀ b : Finset α, ∏ p ∈ s, entry (Y + shift b) p p =
        ∑ t ∈ s.powerset, (∏ p ∈ t, entry Y p p) * ∏ p ∈ s \ t, ind b p := by
      intro b
      rw [← prod_add]
      refine prod_congr rfl fun p _ => ?_
      rw [add_shift_apply, ind_mul_self]
    rw [sum_congr rfl (fun b _ => expand b), sum_comm]
    have inner : ∀ t ∈ s.powerset,
        ∑ b ∈ a.powerset, (∏ p ∈ t, entry Y p p) * ∏ p ∈ s \ t, ind b p =
          if t = ∅ then (if a = s then 1 else 0) else 0 := by
      intro t ht
      rw [mem_powerset] at ht
      rw [← mul_sum, sum_powerset_prod_ind]
      by_cases ht0 : t = ∅
      · subst ht0
        simp [eq_comm]
      · rw [ite_eq_right ht0]
        have hne : s \ t ≠ a := by
          intro h
          have hlt : (s \ t).card < s.card :=
            card_lt_card (sdiff_ssubset ht (nonempty_iff_ne_empty.2 ht0))
          rw [h] at hlt
          omega
        rw [ite_eq_right hne, mul_zero]
    rw [sum_congr rfl inner, sum_ite_eq']
    simp
  · have hne : a ≠ s := by
      intro h
      rw [h] at ha
      omega
    simp [hsT, hne]

end Retrieval
end CDS
