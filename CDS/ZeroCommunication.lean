module

public import Sanity

@[expose] public section

namespace CDS

/-- The additive implementation costs in the repair can be absorbed as soon as the
original protocol communicates one bit. With zero bits there can be no authorized pair. -/
theorem linearCost_of_exact (repair : ExactFromConstantError) : LinearCostDisclosure := by
  intro n hn f R A B _ _ p r a b hbits herr
  by_cases hc : a + b = 0
  · obtain ⟨rfin, _, _, hR, hA, hB⟩ := hbits
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have : Finite R := rfin
    have : Nonempty R := (Nat.card_pos_iff.mp (by rw [hR]; positivity)).1
    have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by
      simpa [Nat.card_eq_fintype_card, ha] using hA)
    have : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by
      simpa [Nat.card_eq_fintype_card, hb] using hB)
    let silent : Protocol (Input n) (Input n) Unit Unit Unit :=
      ⟨fun _ _ _ => (), fun _ _ => (), fun _ _ _ _ => 0⟩
    refine ⟨Unit, Unit, Unit, silent, 0, 0, 0, ⟨?_, ?_⟩, ?_, by simp, by simp⟩
    · intro x y hxy
      let tape := Classical.choice (inferInstance : Nonempty R)
      have h := Sanity.silent_rejected p f x y hxy
        (p.decode x y (p.alice x 0 tape) (p.bob y tape))
        (fun a b => congrArg₂ (p.decode x y) (Subsingleton.elim _ _) (Subsingleton.elim _ _))
        _ herr
      norm_num at h
    · intro x y _ v
      rfl
    · exact ⟨inferInstance, inferInstance, inferInstance, by simp, by simp, by simp⟩
  · obtain ⟨R',A',B',p',r',a',b',hp',hbits',hcomm,htape⟩ :=
      repair n f R A B p r a b hbits herr
    refine ⟨R',A',B',p',r',a',b',hp',hbits',?_,?_⟩
    · have h₁ := Nat.mul_le_mul_right (a+b) (show n+1 ≤ 2*n by omega)
      have h₂ : 1 ≤ n*(a+b) := Nat.mul_pos hn (by omega)
      nlinarith
    · have h₁ := Nat.mul_le_mul (show n+1 ≤ 2*n by omega)
        (show r+a+b+1 ≤ 2*(r+a+b) by omega)
      nlinarith

end CDS
