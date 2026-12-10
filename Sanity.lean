module

public import Statement

@[expose] public section

/-! Controls on the definitions of the statement file.

* The masked protocol is perfect for every predicate. Its tape holds one bit
  for each input of Bob, so for inputs of `n` bits it uses `2 ^ n` fair bits
  and its messages have `2 ^ n + 1` bits. It does not give the polynomial
  bounds.
* A perfect protocol has both errors equal to zero.
* If the message of Alice determines the secret, the privacy error is one on
  every pair of inputs where the predicate is false.
* If the guess of the referee does not depend on the messages, the
  correctness error is one on every pair of inputs where the predicate is
  true. -/

namespace CDS.Sanity

variable {X Y : Type}

/-- The masked protocol. The tape holds one bit for each input of Bob. Bob
sends the bit of his input. For each input of Bob on which the predicate is
true, Alice sends the secret plus the bit of this input. -/
def masked (f : X → Y → Bool) : Protocol X Y (Y → ZMod 2) (Y → ZMod 2) (ZMod 2) where
  alice x s r y := if f x y then s + r y else r y
  bob y r := r y
  decode _ y a b := a y - b

private def flip (f : X → Y → Bool) (x : X) (r : Y → ZMod 2) : Y → ZMod 2 :=
  fun y => if f x y then 1 + r y else r y

private theorem flip_twice (f : X → Y → Bool) (x : X) (r : Y → ZMod 2) :
    flip f x (flip f x r) = r := by
  funext y
  by_cases h : f x y
  · simp [flip, h, ← add_assoc, ZModModule.add_self]
  · simp [flip, h]

private theorem view_flip (f : X → Y → Bool) (x : X) (y : Y) (h : f x y = false)
    (r : Y → ZMod 2) : (masked f).view x y 1 (flip f x r) = (masked f).view x y 0 r := by
  apply Prod.ext
  · funext z
    by_cases hz : f x z
    · simp [Protocol.view, masked, flip, hz, ← add_assoc, ZModModule.add_self]
    · simp [Protocol.view, masked, flip, hz]
  · simp [Protocol.view, masked, flip, h]

theorem masked_perfect (f : X → Y → Bool) : (masked f).Perfect f := by
  constructor
  · intro x y hxy s r
    simp [masked, hxy]
  · intro x y hxy v
    apply Nat.card_congr
    exact {
      toFun := fun ⟨r, hr⟩ => ⟨flip f x r, (view_flip f x y hxy r).trans hr⟩
      invFun := fun ⟨r, hr⟩ => ⟨flip f x r, by
        rw [← view_flip f x y hxy (flip f x r), flip_twice, hr]⟩
      left_inv := fun r => Subtype.ext (flip_twice f x r.val)
      right_inv := fun r => Subtype.ext (flip_twice f x r.val) }

theorem masked_bits (n : ℕ) (f : Input n → Input n → Bool) :
    (masked f).Bits (2 ^ n) (2 ^ n) 1 := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩ <;>
    simp [Nat.card_eq_fintype_card]

/-- A perfect protocol has both errors equal to zero. -/
theorem perfect_errors {R A B : Type} [Fintype A] [Fintype B] (p : Protocol X Y R A B)
    (f : X → Y → Bool) (h : p.Perfect f) : p.Errors f 0 := by
  constructor
  · intro x y hxy s
    have hempty : IsEmpty {r : R //
        decide (p.decode x y (p.alice x s r) (p.bob y r) ≠ s) = true} :=
      ⟨fun ⟨r, hr⟩ => of_decide_eq_true hr (h.1 x y hxy s r)⟩
    unfold mass
    rw [Nat.card_of_isEmpty]
    simp
  · intro x y hxy
    unfold distance mass
    simp [h.2 x y hxy]

private theorem card_fibers {R O : Type} [Fintype O] [Finite R] (g : R → O) :
    ∑ o, Nat.card {r : R // g r = o} = Nat.card R := by
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv g)]

private theorem sum_mass {R O : Type} [Fintype O] [Finite R] [Nonempty R] (g : R → O) :
    ∑ o, mass g o = 1 := by
  unfold mass
  rw [← Finset.sum_div, ← Nat.cast_sum, card_fibers, div_self]
  exact_mod_cast (Nat.card_pos (α := R)).ne'

private theorem mass_nonneg {R O : Type} (g : R → O) (o : O) : 0 ≤ mass g o := by
  unfold mass
  positivity

private theorem mass_empty {R O : Type} (g : R → O) (o : O) (h : ∀ r, g r ≠ o) :
    mass g o = 0 := by
  have : IsEmpty {r : R // g r = o} := ⟨fun ⟨r, hr⟩ => h r hr⟩
  unfold mass
  rw [Nat.card_of_isEmpty]
  simp

/-- If the message of Alice determines the secret, no error bound below one
holds on a predicate that is false somewhere. -/
theorem cleartext_rejected {R A B : Type} [Fintype A] [Fintype B] [Finite R] [Nonempty R]
    (p : Protocol X Y R A B) (g : A → ZMod 2) (h : ∀ x s r, g (p.alice x s r) = s)
    (f : X → Y → Bool) (x : X) (y : Y) (hxy : f x y = false) (ε : ℝ)
    (herr : p.Errors f ε) : 1 ≤ ε := by
  refine le_trans (le_of_eq ?_) (herr.2 x y hxy)
  have hsplit : ∀ o : A × B, |mass (p.view x y 0) o - mass (p.view x y 1) o| =
      mass (p.view x y 0) o + mass (p.view x y 1) o := by
    intro o
    by_cases ho : g o.1 = 0
    · have hz : mass (p.view x y 1) o = 0 := by
        apply mass_empty
        intro r hr
        have h1 := h x 1 r
        rw [show p.alice x 1 r = o.1 from congrArg Prod.fst hr, ho] at h1
        exact zero_ne_one h1
      rw [hz, sub_zero, add_zero, abs_of_nonneg (mass_nonneg _ _)]
    · have hz : mass (p.view x y 0) o = 0 := by
        apply mass_empty
        intro r hr
        have h0 := h x 0 r
        rw [show p.alice x 0 r = o.1 from congrArg Prod.fst hr] at h0
        exact ho h0
      rw [hz, zero_sub, abs_neg, zero_add, abs_of_nonneg (mass_nonneg _ _)]
  unfold distance
  simp only [hsplit]
  rw [Finset.sum_add_distrib, sum_mass, sum_mass]
  norm_num

/-- If the guess of the referee does not depend on the messages, no error
bound below one holds on a predicate that is true somewhere. -/
theorem silent_rejected {R A B : Type} [Fintype A] [Fintype B] [Finite R] [Nonempty R]
    (p : Protocol X Y R A B) (f : X → Y → Bool) (x : X) (y : Y) (hxy : f x y = true)
    (c : ZMod 2) (h : ∀ a b, p.decode x y a b = c) (ε : ℝ) (herr : p.Errors f ε) :
    1 ≤ ε := by
  refine le_trans (le_of_eq ?_) (herr.1 x y hxy (c + 1))
  have hc : ∀ c : ZMod 2, c ≠ c + 1 := by decide
  have hall : ∀ r : R,
      decide (p.decode x y (p.alice x (c + 1) r) (p.bob y r) ≠ c + 1) = true := by
    intro r
    rw [h]
    exact decide_eq_true (hc c)
  unfold mass
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), div_self]
  exact_mod_cast (Nat.card_pos (α := R)).ne'

end CDS.Sanity
