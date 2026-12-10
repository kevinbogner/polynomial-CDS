module

public import CDS.Averages

@[expose] public section

namespace CDS.Quantum.Pad

open scoped BigOperators Classical

noncomputable section

def keyBit (b : Bool) : ZMod 2 := if b then 1 else 0

def readBit (b : ZMod 2) : Bool := decide (b = 1)

@[simp] theorem readBit_keyBit (b : Bool) : readBit (keyBit b) = b := by
  cases b <;> decide

variable {X Y R A B : Type} [Fintype R] [Nonempty R] [Fintype A] [Fintype B]
variable (p : CDS.Protocol X Y R A B) (x : X) (y : Y)

/-- Two independent complete classical transcripts disclose the two key bits. -/
def keyLaw (k : Bool × Bool) (t : (A × B) × (A × B)) : ℂ :=
  (CDS.mass (p.view x y (keyBit k.1)) t.1 : ℝ) *
    (CDS.mass (p.view x y (keyBit k.2)) t.2 : ℝ)

theorem keyLaw_sum (k : Bool × Bool) : ∑ t, keyLaw p x y k t = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [keyLaw]
  simp_rw [← Finset.mul_sum, ← Complex.ofReal_sum, CDS.sum_mass,
    Complex.ofReal_one, mul_one]
  rw [← Complex.ofReal_sum, CDS.sum_mass, Complex.ofReal_one]

def guessKey (t : (A × B) × (A × B)) : Bool × Bool :=
  (readBit (p.decode x y t.1.1 t.1.2), readBit (p.decode x y t.2.1 t.2.2))

omit [Fintype R] [Nonempty R] [Fintype A] [Fintype B] in
theorem keyLaw_correct {f : X → Y → Bool} (h : p.Perfect f) (hxy : f x y = true)
    (k : Bool × Bool) (t : (A × B) × (A × B)) (ht : keyLaw p x y k t ≠ 0) :
    guessKey p x y t = k := by
  have recover (b : Bool) (v : A × B) (hp : CDS.mass (p.view x y (keyBit b)) v ≠ 0) :
      readBit (p.decode x y v.1 v.2) = b := by
    obtain ⟨⟨r,hr⟩⟩ : Nonempty {r : R // p.view x y (keyBit b) r = v} := by
      by_contra! h0
      apply hp
      simp only [CDS.mass, Nat.card_of_isEmpty, Nat.cast_zero, zero_div]
    rw [← hr]
    exact (congrArg readBit (h.1 x y hxy _ r)).trans (readBit_keyBit b)
  refine Prod.ext (recover _ _ ?_) (recover _ _ ?_)
  · intro hm
    exact ht (by simp [keyLaw, hm])
  · intro hm
    exact ht (by simp [keyLaw, hm])

omit [Fintype R] [Nonempty R] [Fintype A] [Fintype B] in
theorem keyLaw_private {f : X → Y → Bool} (h : p.Perfect f) (hxy : f x y = false)
    (k : Bool × Bool) (t : (A × B) × (A × B)) :
    keyLaw p x y k t = keyLaw p x y (false,false) t := by
  have bitLaw (b : Bool) (v : A × B) :
      CDS.mass (p.view x y (keyBit b)) v = CDS.mass (p.view x y (keyBit false)) v := by
    cases b with
    | false => rfl
    | true =>
      simp only [CDS.mass, keyBit, Bool.false_eq_true, ite_false, ite_true]
      rw [h.2 x y hxy v]
  simp only [keyLaw]
  rw [bitLaw k.1 t.1, bitLaw k.2 t.2]

end
end CDS.Quantum.Pad
