import FRouting.ThresholdSignRank
import FRouting.Walsh

/-!
# Boolean inner product and its sign matrix

This file connects the Boolean convention used by the routing theorem to the
Walsh matrix.  With `S_f = 2f-1`, mod-two inner product has sign matrix `-W`.
-/

namespace FRouting

open Finset Matrix

/-- Mod-two inner product as a Boolean function. -/
def innerProductBool (n : ℕ)
    (x y : Fin n → ZMod 2) : Bool :=
  decide ((∑ i, x i * y i : ZMod 2) = 1)

/-- The paper's Boolean sign convention gives the global negation of the
Walsh matrix. -/
theorem booleanSignMatrix_innerProduct_eq_neg_walsh (n : ℕ) :
    booleanSignMatrix (innerProductBool n) = -walsh n := by
  ext x y
  let a : ZMod 2 := ∑ i, x i * y i
  by_cases ha : a = 0
  · simp [booleanSignMatrix, innerProductBool, walsh_apply, a, ha]
  · have hone : a = 1 := by
      have hall : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
      exact hall a ha
    simp [booleanSignMatrix, innerProductBool, walsh_apply, a, hone]

/-- The two global sign conventions have the same sign rank. -/
theorem signRank_innerProduct_eq_signRank_walsh (n : ℕ) :
    signRank (booleanSignMatrix (innerProductBool n)) = signRank (walsh n) := by
  rw [booleanSignMatrix_innerProduct_eq_neg_walsh, signRank_neg]

/-- Global negation does not change whether a matrix realizes the matching
globally negated sign pattern. -/
theorem realizesSignPattern_neg_iff {S H : Matrix (Fin n → ZMod 2)
    (Fin n → ZMod 2) ℝ} :
    RealizesSignPattern (-S) (-H) ↔ RealizesSignPattern S H := by
  constructor <;> intro h x y
  · simpa [RealizesSignPattern] using h x y
  · simpa [RealizesSignPattern] using h x y

end FRouting
