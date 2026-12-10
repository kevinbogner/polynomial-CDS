module

public import CDS.QuantumPadEncode
public import CDS.QuantumPadLaw

@[expose] public section

namespace CDS.Quantum.Pad

open Matrix
open scoped BigOperators ComplexOrder Kronecker Classical

noncomputable section

abbrev Tape (R : Type) := Key × (R × R)
abbrev Transcript (A B : Type) := (A × B) × (A × B)

/-- Group the two messages by key bit instead of by sender. -/
def wireOrder (A B : Type) : ((Qubit × (A × A)) × (B × B)) ≃ (Qubit × Transcript A B) where
  toFun i := (i.1.1, ((i.1.2.1,i.2.1),(i.1.2.2,i.2.2)))
  invFun i := ((i.1,(i.2.1.1,i.2.2.1)),(i.2.1.2,i.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

variable {X Y R A B : Type} [Fintype R] [Nonempty R] [Fintype A] [Fintype B]
variable (p : CDS.Protocol X Y R A B)

def aliceLabel (x : X) (t : Tape R) : A × A :=
  (p.alice x (keyBit t.1.1) t.2.1, p.alice x (keyBit t.1.2) t.2.2)

def bobLabel (y : Y) (t : Tape R) : B × B :=
  (p.bob y t.2.1, p.bob y t.2.2)

private theorem cMass {U V : Type} [Fintype U] [DecidableEq V] (g : U → V) (v : V) :
    (CDS.mass g v : ℂ) = (Fintype.card U : ℂ)⁻¹ *
      ∑ u, if g u = v then (1:ℂ) else 0 := by
  rw [CDS.mass_sum, Nat.card_eq_fintype_card, Complex.ofReal_div, Complex.ofReal_sum]
  simp [Complex.ofReal_natCast, apply_ite, div_eq_inv_mul]

private theorem coordinate {A B : Type} [DecidableEq A] [DecidableEq B] (a : A × A) (b : B × B)
    (i j : (Qubit × (A × A)) × (B × B)) (z : ℂ) :
    z * basisProjector a i.1.2 j.1.2 * basisProjector b i.2 j.2 =
      if (wireOrder A B i).2 = (wireOrder A B j).2 then
        z * (if (a.1,b.1) = ((wireOrder A B i).2).1 then 1 else 0) *
          (if (a.2,b.2) = ((wireOrder A B i).2).2 then 1 else 0)
      else 0 := by
  rcases i with ⟨⟨i,⟨a₁,a₂⟩⟩,⟨b₁,b₂⟩⟩
  rcases j with ⟨⟨j,⟨c₁,c₂⟩⟩,⟨d₁,d₂⟩⟩
  rcases a with ⟨a,a'⟩
  rcases b with ⟨b,b'⟩
  simp only [wireOrder, Equiv.coe_fn_mk, basisProjector, Matrix.single_apply, Prod.mk.injEq]
  by_cases h : a = a₁ ∧ a' = a₂ ∧ b = b₁ ∧ b' = b₂
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    split_ifs <;> simp_all
  · split_ifs <;> simp_all

omit [Nonempty R] in
private theorem tape_sum {V : Type} [AddCommMonoid V] (g : Tape R → V) :
    ∑ t, g t = ∑ k : Key, ∑ r : R, ∑ s : R, g (k,(r,s)) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _

variable [DecidableEq R] [DecidableEq A] [DecidableEq B]

set_option maxHeartbeats 600000 in
theorem message_view (x : X) (y : Y) (M : Operator Qubit) :
    (sendChannel Prod.fst (aliceLabel p x)).both (classicalChannel (bobLabel p y))
        (start (Tape R) M) =
      (ciphertext (keyLaw p x y) M).submatrix (wireOrder A B) (wireOrder A B) := by
  rw [encode]
  ext i j
  have co (u : Tape R) := coordinate (aliceLabel p x u) (bobLabel p y u) i j
    (cipher u.1 M i.1.1 j.1.1)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply,
    ciphertext]
  change (∑ u : Tape R, (Fintype.card (Tape R) : ℂ)⁻¹ *
    (cipher u.1 M i.1.1 j.1.1 * basisProjector (aliceLabel p x u) i.1.2 j.1.2 *
      basisProjector (bobLabel p y u) i.2 j.2)) = _
  simp_rw [co]
  by_cases e : (wireOrder A B i).2 = (wireOrder A B j).2
  · simp only [ite_eq_left e, tape_sum, keyLaw, cMass]
    apply Finset.sum_congr rfl
    intro k _
    simp only [aliceLabel, bobLabel, CDS.Protocol.view, wireOrder, Equiv.coe_fn_mk]
    have factor (z : ℂ) (F G : R → ℂ) :
        (∑ r, ∑ s, (Fintype.card (Tape R) : ℂ)⁻¹ * ((z * F r) * G s)) =
          (4 : ℂ)⁻¹ * (((Fintype.card R : ℂ)⁻¹ * ∑ r, F r) *
           ((Fintype.card R : ℂ)⁻¹ * ∑ s, G s)) * z := by
      let c : ℂ := (Fintype.card (Tape R) : ℂ)⁻¹
      calc
        _ = ∑ r, (c * z * F r) * ∑ s, G s := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          dsimp [c]
          ring
        _ = (c * z * ∑ r, F r) * ∑ s, G s := by rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = _ := by
          dsimp [c, Tape, Key]
          simp [Fintype.card_prod, _root_.mul_inv_rev]
          ring
    exact factor (cipher k M i.1.1 j.1.1)
      (fun r => if p.view x y (keyBit k.1) r = (i.1.2.1,i.2.1) then 1 else 0)
      (fun s => if p.view x y (keyBit k.2) s = (i.1.2.2,i.2.2) then 1 else 0)
  · simp [e]

end
end CDS.Quantum.Pad
