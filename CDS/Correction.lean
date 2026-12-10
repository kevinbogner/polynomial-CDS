module

public import CDS.Fibers

@[expose] public section

/-! Scale the positive and negative discrepancies by the number of wrong
guesses. They have equal mass. Filling both histograms at the same atom makes
them exactly sampleable on the original tape and cancels every discrepancy. -/
noncomputable section

namespace CDS
open scoped BigOperators Classical
open Finset

theorem correction {R X : Type} [Fintype R] [Fintype X] [Nonempty X]
    (f : Bit → R → X) (J : ℕ) (h : J * excess (f 1) (f 0) ≤ Nat.card R) :
    ∃ g : Bit → R → X, ∀ v, J * count (f 0) v + count (g 0) v =
                              J * count (f 1) v + count (g 1) v := by
  let v₀ : X := Classical.choice inferInstance
  let fill := Nat.card R - J * excess (f 1) (f 0)
  let w (a b : Bit) (v : X) :=
    J * (count (f a) v - count (f b) v) + (if v = v₀ then fill else 0)
  have total (a b : Bit) : ∑ v, w a b v = J * excess (f a) (f b) + fill := by
    simp [w, sum_add_distrib, mul_sum, excess]
  have size : J * excess (f 1) (f 0) + fill = Nat.card R := by dsimp [fill]; omega
  obtain ⟨g₀,h₀⟩ := sample_counts (R := R) (w 1 0) ((total 1 0).trans size)
  obtain ⟨g₁,h₁⟩ := sample_counts (R := R) (w 0 1) (by rw [total, excess_symm, size])
  refine ⟨fun s => if s = 0 then g₀ else g₁, fun v => ?_⟩
  simp only [eq_self, ↓reduceIte, one_ne_zero, h₀, h₁, w]
  have eq : count (f 0) v + (count (f 1) v - count (f 0) v) =
            count (f 1) v + (count (f 0) v - count (f 1) v) := by omega
  simpa only [mul_add, add_assoc] using congrArg (fun z => J * z + (if v = v₀ then fill else 0)) eq

end CDS
