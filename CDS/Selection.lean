module

public import CDS.Fibers

@[expose] public section

/-! Alice masks two candidates and permutes them. Bob reveals the chosen
position and adds his own share to the released key. For each desired physical
transcript, the compatible pads and permutation are unique whenever its
decoded sum agrees with the chosen candidate plus Bob's share. -/
noncomputable section

namespace CDS.Selection
open scoped Classical
variable {X : Type} [AddCommGroup X]

abbrev Noise (X : Type) := Bool × X × X
abbrev View (X : Type) := (X × X) × Bool × X

def alice (a₀ a₁ : X) (t : Noise X) : X × X :=
  if t.1 then (a₁ + t.2.2, a₀ + t.2.1) else (a₀ + t.2.1, a₁ + t.2.2)

def bob (choice : Bool) (x : X) (t : Noise X) : Bool × X :=
  let pos := t.1 ^^ choice
  (pos, x - (if choice then t.2.2 else t.2.1))

def recover (v : View X) : X := (if v.2.1 then v.1.2 else v.1.1) + v.2.2

theorem recover_pair (a₀ a₁ : X) (choice : Bool) (x : X) (t : Noise X) :
    recover (alice a₀ a₁ t, bob choice x t) = (if choice then a₁ else a₀) + x := by
  rcases t with ⟨π,k,l⟩
  cases π <;> cases choice <;> simp [recover, alice, bob]

def pads (a₀ a₁ : X) (choice : Bool) (v : View X) : Noise X :=
  let π := v.2.1 ^^ choice
  (π, (if π then v.1.2 else v.1.1) - a₀, (if π then v.1.1 else v.1.2) - a₁)

theorem pads_pair (a₀ a₁ : X) (choice : Bool) (x : X) (t : Noise X) :
    pads a₀ a₁ choice (alice a₀ a₁ t, bob choice x t) = t := by
  rcases t with ⟨π,k,l⟩
  cases π <;> cases choice <;> simp [pads, alice, bob]

theorem pair_pads (a₀ a₁ : X) (choice : Bool) (x : X) (v : View X)
    (h : (if choice then a₁ else a₀) + x = recover v) :
    (alice a₀ a₁ (pads a₀ a₁ choice v), bob choice x (pads a₀ a₁ choice v)) = v := by
  rcases v with ⟨⟨c,d⟩,pos,key⟩
  cases choice <;> cases pos <;> simp [pads, alice, bob, recover] at h ⊢ <;> abel_nf at * <;> grind

theorem fiber {T : Type} (a₀ a₁ : T → X) (choice : T → Bool) (x : T → X) (v : View X) :
    count (fun t : T × Noise X =>
      (alice (a₀ t.1) (a₁ t.1) t.2, bob (choice t.1) (x t.1) t.2)) v =
    count (fun t => (if choice t then a₁ t else a₀ t) + x t) (recover v) := by
  apply Nat.card_congr
  exact {
    toFun := fun ⟨⟨t,z⟩,ht⟩ => ⟨t,(recover_pair _ _ _ _ z).symm.trans (congrArg recover ht)⟩
    invFun := fun ⟨t,ht⟩ =>
      ⟨(t,pads (a₀ t) (a₁ t) (choice t) v), pair_pads _ _ _ _ v ht⟩
    left_inv := by
      rintro ⟨⟨t,z⟩,ht⟩
      apply Subtype.ext
      change (t,pads (a₀ t) (a₁ t) (choice t) v) = (t,z)
      rw [← ht]
      exact congrArg (Prod.mk t) (pads_pair _ _ _ _ _)
    right_inv := fun _ => rfl }

end CDS.Selection
