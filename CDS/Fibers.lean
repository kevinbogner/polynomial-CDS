module

public import CDS.Interfaces

@[expose] public section

/-! All probabilities here come from counting finite tapes. An arbitrary
histogram of the right total size has a deterministic sampler. For two laws
on the same tape, total variation is the normalized sum of positive excesses. -/
noncomputable section

namespace CDS
open scoped BigOperators Classical
open Finset

def count {R A : Type} (f : R → A) (v : A) : ℕ := Nat.card {r : R // f r = v}

theorem count_sum {R A : Type} [Fintype R] (f : R → A) (v : A) :
    count f v = ∑ r, if f r = v then 1 else 0 := by
  simp [count, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

theorem total_count {R A : Type} [Fintype R] [Fintype A] (f : R → A) :
    ∑ v, count f v = Nat.card R := by
  simp_rw [count_sum]
  rw [sum_comm]
  simp [Nat.card_eq_fintype_card]

theorem count_reindex {R T A : Type} (e : R ≃ T) (f : T → A) (a : A) :
    count (fun r => f (e r)) a = count f a :=
  Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

theorem sample_counts {R A : Type} [Fintype R] [Fintype A] (w : A → ℕ)
    (hw : ∑ v, w v = Nat.card R) : ∃ f : R → A, ∀ v, count f v = w v := by
  obtain ⟨e⟩ : Nonempty (R ≃ (Σ v, Fin (w v))) := by
    apply Fintype.card_eq.mp
    simpa [Nat.card_eq_fintype_card] using hw.symm
  refine ⟨fun r => (e r).1, fun v => ?_⟩
  rw [count_reindex e Sigma.fst]
  let g : {s : (Σ v, Fin (w v)) // s.1 = v} ≃ Fin (w v) :=
    { toFun := fun ⟨⟨_,i⟩,h⟩ => h ▸ i
      invFun := fun i => ⟨⟨v,i⟩,rfl⟩
      left_inv := by rintro ⟨⟨_,i⟩,rfl⟩; rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr g).trans (Nat.card_fin _)

def excess {R A : Type} [Fintype A] (f g : R → A) : ℕ := ∑ v, (count f v - count g v)

theorem excess_symm {R A : Type} [Fintype R] [Fintype A] (f g : R → A) :
    excess f g = excess g f := by
  have eq : ∑ v, ((count f v - count g v) + count g v) =
      ∑ v, ((count g v - count f v) + count f v) := by
    apply sum_congr rfl
    intro v _
    omega
  simpa only [sum_add_distrib, total_count, Nat.add_right_cancel_iff, excess] using eq

theorem distance_eq_excess {R A : Type} [Fintype R] [Fintype A] (f g : R → A) :
    distance f g = (excess f g : ℝ) / Nat.card R := by
  have atom (v : A) : |mass f v - mass g v| =
      (((count f v - count g v : ℕ) : ℝ) + ((count g v - count f v : ℕ) : ℝ)) / Nat.card R := by
    unfold mass
    change |(count f v : ℝ) / _ - (count g v : ℝ) / _| = _
    rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (Nat.card R) : 0 ≤ (Nat.card R : ℝ))]
    congr 1
    rcases le_total (count f v) (count g v) with h | h
    · have h' : (count f v : ℝ) ≤ count g v := by exact_mod_cast h
      simp [Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr h')]
    · have h' : (count g v : ℝ) ≤ count f v := by exact_mod_cast h
      simp [Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr h')]
  unfold distance
  simp_rw [atom]
  rw [← sum_div, sum_add_distrib]
  simp only [← Nat.cast_sum]
  change ((excess f g : ℝ) + excess g f) / _ / 2 = _
  rw [excess_symm g f]
  ring

end CDS
