module

public import CDS.Selection
public import CDS.Correction

@[expose] public section

/-! The hidden guess. The two ordinary messages are shares of a transcript in
a finite group: the share of Alice depends on her input, the secret and the
tape, and the share of Bob on his input and the tape. The senders share a
uniform guess of the input of Bob and independent tapes for the ordinary and
correction transcripts. On a wrong guess the referee receives the
sum of the two shares. On a right guess the referee receives a target sample,
which Alice computes from her input and the guess. Hidden selection keeps the
referee from learning which case occurred, so the whole transcript of the
referee is a function of this one value and of independent uniform strings. -/
noncomputable section

namespace CDS.Guess
open scoped BigOperators Classical

structure Shares (X Y R G : Type) where
  alice : X → Bit → R → G
  bob : Y → R → G
  decode : X → Y → G → Bit

variable {X Y R G : Type} [AddCommGroup G] (p : Shares X Y R G)

def ordinary (x : X) (y : Y) (s : Bit) (r : R) : G := p.alice x s r + p.bob y r

abbrev Target (X Y R G : Type) := X → Y → Bit → R → G

variable (target : Target X Y R G)

def protocol : Protocol X Y ((Y × (R × R)) × Selection.Noise G) (G × G) (Bool × G) where
  alice x s := fun ⟨⟨j,r⟩,z⟩ => Selection.alice (p.alice x s r.1) (target x j s r.2) z
  bob y := fun ⟨⟨j,r⟩,z⟩ => Selection.bob (decide (j = y)) (if j = y then 0 else p.bob y r.1) z
  decode x y a b := p.decode x y (Selection.recover (a,b))

private theorem selected_sum (x : X) (y : Y) (s : Bit) (j : Y) (r : R × R) :
    (if decide (j = y) = true then target x j s r.2 else p.alice x s r.1) +
      (if j = y then 0 else p.bob y r.1) =
      if j = y then target x y s r.2 else ordinary p x y s r.1 := by
  by_cases h : j = y
  · subst j
    simp
  · simp [h, ordinary]

/-- A right guess has one chance in the number of inputs of Bob. -/
theorem guessed_count {Y R O : Type} [Fintype Y] [Fintype R] (y : Y) (f g : R → O) (v : O) :
    count (fun t : Y × R => if t.1 = y then g t.2 else f t.2) v =
      (Fintype.card Y - 1) * count f v + count g v := by
  simp only [count_sum, Fintype.sum_prod_type]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ y)]
  simp only [ite_true, eq_self]
  congr 1
  calc
    _ = ∑ _ ∈ Finset.univ.erase y, ∑ r : R, if f r = v then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [Finset.ne_of_mem_erase hj]
    _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]

private theorem count_fst {O : Type} [Fintype R] (f : R → O) (w : O) :
    count (fun t : R × R => f t.1) w = count f w * Fintype.card R := by
  let e : {t : R × R // f t.1 = w} ≃ {r : R // f r = w} × R :=
    { toFun := fun t => (⟨t.1.1,t.2⟩,t.1.2)
      invFun := fun t => ⟨(t.1.1,t.2),t.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [count, Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := R)]
  rfl

theorem perfect [Fintype Y] [Fintype R] (f : X → Y → Bool)
    (correct : ∀ x y, f x y = true → ∀ s r, p.decode x y (ordinary p x y s r) = s)
    (trueTarget : ∀ x y, f x y = true → ∀ s r, target x y s r = ordinary p x y s r)
    (falseTarget : ∀ x y, f x y = false → ∀ v,
      (Fintype.card Y - 1) * count (ordinary p x y 0) v + count (target x y 0) v =
      (Fintype.card Y - 1) * count (ordinary p x y 1) v + count (target x y 1) v) :
    (protocol p target).Perfect f := by
  constructor
  · rintro x y hxy s ⟨⟨j,r⟩,z⟩
    change p.decode x y (Selection.recover (Selection.alice _ _ z, Selection.bob _ _ z)) = s
    rw [Selection.recover_pair, selected_sum, trueTarget x y hxy]
    split <;> apply correct x y hxy
  · intro x y hxy v
    let w := Selection.recover v
    have fiber (s : Bit) : count ((protocol p target).view x y s) v =
        ((Fintype.card Y - 1) * count (ordinary p x y s) w + count (target x y s) w) *
        Fintype.card R := by
      unfold Protocol.view protocol
      rw [Selection.fiber (fun t : Y × (R × R) => p.alice x s t.2.1)
        (fun t => target x t.1 s t.2.2)
        (fun t => decide (t.1 = y)) (fun t => if t.1 = y then 0 else p.bob y t.2.1)]
      simp_rw [selected_sum]
      rw [guessed_count y (fun t : R × R => ordinary p x y s t.1)
        (fun t : R × R => target x y s t.2) w]
      have snd := count_reindex (Equiv.prodComm R R) (fun t : R × R => target x y s t.1) w
      change count (fun t : R × R => target x y s t.2) w = _ at snd
      rw [snd, count_fst, count_fst]
      ring
    exact (fiber 0).trans ((congrArg (· * Fintype.card R) (falseTarget x y hxy w)).trans
      (fiber 1).symm)

theorem targets [Fintype R] [Fintype G] (f : X → Y → Bool) (J : ℕ)
    (h : ∀ x y, f x y = false →
      J * excess (ordinary p x y 1) (ordinary p x y 0) ≤ Nat.card R) :
    ∃ target : Target X Y R G,
      (∀ x y, f x y = true → ∀ s r, target x y s r = ordinary p x y s r) ∧
      (∀ x y, f x y = false → ∀ v,
        J * count (ordinary p x y 0) v + count (target x y 0) v =
        J * count (ordinary p x y 1) v + count (target x y 1) v) := by
  let g (x : X) (y : Y) : Bit → R → G :=
    if hxy : f x y = false then (correction (ordinary p x y) J (h x y hxy)).choose
    else ordinary p x y
  refine ⟨g, ?_, ?_⟩
  · intro x y hxy s r
    simp [g,hxy]
  · intro x y hxy
    simpa [g,hxy] using (correction (ordinary p x y) J (h x y hxy)).choose_spec

end CDS.Guess
