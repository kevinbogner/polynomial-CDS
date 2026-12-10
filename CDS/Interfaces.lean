module

public import Statement

@[expose] public section

/-! Notation shared by the proofs: a bit as an element of `ZMod 2`, and words
of bits. The notions of the statement file, `mass` and `distance`, are the
ones that the reused counting modules work with. -/

namespace CDS

abbrev Bit := ZMod 2

/-- A Boolean as a bit. -/
def bit (a : Bool) : Bit := if a then 1 else 0

/-- Words of `a` bits. -/
abbrev Word (a : ℕ) := Fin a → Bit

theorem bit_cases : ∀ s : Bit, s = 0 ∨ s = 1 := by decide

end CDS
