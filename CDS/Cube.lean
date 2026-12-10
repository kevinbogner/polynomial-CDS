module

public import Mathlib

@[expose] public section

/-! Functions of an address with values in `ZMod 2`. An address is the set of
its bits that are one, so it is a finite set `b : Finset α` of positions. The
coefficient of a function `g` at a set `a` is the sum of `g` over the subsets
of `a`, which is the coefficient of the monomial of `a` when `g` is written as
a polynomial in the address bits. The function `g` has degree at most `T` if
its coefficients at all sets with more than `T` elements vanish.

A query table has one coordinate for each square-free monomial of degree at most
two. Shifting by an address adds the values of these monomials at the address. -/

namespace CDS
namespace Retrieval

variable {α : Type} [DecidableEq α]

theorem zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

theorem zmod2_eq_of_iff : ∀ x y e : ZMod 2, (x = e ↔ y = e) → x = y := by decide

/-- The bit of the position `p` in the address `b`. -/
def ind (b : Finset α) (p : α) : ZMod 2 := if p ∈ b then 1 else 0

theorem ind_eq_one {b : Finset α} {p : α} : ind b p = 1 ↔ p ∈ b := by
  unfold ind
  split_ifs with h <;> simp [h]

theorem ind_eq_zero {b : Finset α} {p : α} : ind b p = 0 ↔ p ∉ b := by
  unfold ind
  split_ifs with h <;> simp [h]

theorem ind_mul_self (b : Finset α) (p : α) : ind b p * ind b p = ind b p := by
  unfold ind
  split_ifs <;> simp

/-- The bit of `p` does not see whether another position `q` is in the address. -/
theorem ind_insert_erase {q p : α} (h : p ≠ q) (b : Finset α) :
    ind (insert q b) p = ind (b.erase q) p := by
  simp [ind, h]

/-- A sum over the subsets of `a` vanishes if the summand does not depend on
a position `q` of `a`. -/
theorem sum_powerset_pair {a : Finset α} {q : α} (hq : q ∈ a) (H : Finset α → ZMod 2)
    (hH : ∀ b, H (insert q b) = H (b.erase q)) : ∑ b ∈ a.powerset, H b = 0 := by
  refine Finset.sum_involution (fun b _ => if q ∈ b then b.erase q else insert q b) ?_ ?_ ?_ ?_
  · intro b _
    by_cases hqb : q ∈ b
    · have h := hH (b.erase q)
      rw [Finset.insert_erase hqb, Finset.erase_idem] at h
      simp only [hqb, ite_true, h]
      exact CharTwo.add_self_eq_zero _
    · have h := hH b
      rw [Finset.erase_eq_of_notMem hqb] at h
      simp only [hqb, ite_false, h]
      exact CharTwo.add_self_eq_zero _
  · intro b _ _ h
    by_cases hqb : q ∈ b
    · simp only [hqb, ite_true] at h
      have h' : q ∈ b.erase q := by rw [h]; exact hqb
      simp at h'
    · simp only [hqb, ite_false] at h
      exact hqb (by rw [← h]; exact Finset.mem_insert_self q b)
  · intro b hb
    rw [Finset.mem_powerset] at hb ⊢
    by_cases hqb : q ∈ b
    · simp only [hqb, ite_true]
      exact (Finset.erase_subset q b).trans hb
    · simp only [hqb, ite_false]
      exact Finset.insert_subset hq hb
  · intro b _
    by_cases hqb : q ∈ b
    · simp [hqb, Finset.insert_erase hqb]
    · simp [hqb, Finset.erase_insert hqb]

/-- The product of the bits of the positions of `t` says whether `t` lies in
the address. -/
theorem prod_ind (t b : Finset α) : ∏ p ∈ t, ind b p = if t ⊆ b then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun p hp => ind_eq_one.2 (h hp)
  · obtain ⟨p, hp, hpb⟩ := Finset.not_subset.1 h
    exact Finset.prod_eq_zero hp (ind_eq_zero.2 hpb)

/-- The monomial of `t` has the coefficient one at `t` and zero elsewhere. -/
theorem sum_powerset_prod_ind (t a : Finset α) :
    ∑ b ∈ a.powerset, ∏ p ∈ t, ind b p = if t = a then 1 else 0 := by
  by_cases hta : t = a
  · subst hta
    rw [ite_eq_left rfl, Finset.sum_eq_single t]
    · rw [prod_ind, ite_eq_left (Finset.Subset.refl t)]
    · intro b hb hne
      rw [Finset.mem_powerset] at hb
      rw [prod_ind, ite_eq_right]
      intro h
      exact hne (Finset.Subset.antisymm hb h)
    · intro h
      exact absurd (Finset.mem_powerset.2 (Finset.Subset.refl t)) h
  · rw [ite_eq_right hta]
    by_cases hsub : t ⊆ a
    · obtain ⟨q, hqa, hqt⟩ : ∃ q, q ∈ a ∧ q ∉ t := by
        by_contra hcon
        push Not at hcon
        exact hta (Finset.Subset.antisymm hsub hcon)
      refine sum_powerset_pair hqa _ ?_
      intro b
      refine Finset.prod_congr rfl ?_
      intro p hp
      exact ind_insert_erase (fun h => hqt (by rw [← h]; exact hp)) b
    · obtain ⟨p, hp, hpa⟩ := Finset.not_subset.1 hsub
      refine Finset.sum_eq_zero ?_
      intro b hb
      rw [Finset.mem_powerset] at hb
      exact Finset.prod_eq_zero hp (ind_eq_zero.2 fun h => hpa (hb h))

/-- The constant is indexed by `none`. An unordered pair of equal positions
indexes a linear monomial, and a pair of distinct positions indexes a quadratic. -/
abbrev Tab (α : Type) := Option (Sym2 α) → ZMod 2

def entry (Y : Tab α) (q p : α) : ZMod 2 := Y (some (Sym2.mk q p))

/-- The vector of monomial evaluations at the address. -/
def shift (b : Finset α) : Tab α
  | none => 1
  | some z => Sym2.lift ⟨fun q p => ind b q * ind b p, fun _ _ => mul_comm _ _⟩ z

theorem add_shift_apply (Y : Tab α) (b : Finset α) (q p : α) :
    entry (Y + shift b) q p = entry Y q p + ind b q * ind b p := rfl

/-- The number of entries in one transmitted or shared query table. -/
def tableBits (n : ℕ) := 1 + n + n.choose 2

theorem card_tab [Fintype α] :
    Fintype.card (Tab α) = 2 ^ tableBits (Fintype.card α) := by
  rw [Fintype.card_fun, Fintype.card_option, Sym2.card, Nat.choose_succ_succ,
    Nat.choose_one_right, ZMod.card]
  unfold tableBits
  congr 1
  change _ + (Fintype.card α).choose 2 + 1 = _
  omega

/-- The coefficient of `g` at the set `a`. -/
def coeff (g : Finset α → ZMod 2) (a : Finset α) : ZMod 2 := ∑ b ∈ a.powerset, g b

/-- The function `g` has degree at most `T`. -/
def Deg (g : Finset α → ZMod 2) (T : ℕ) : Prop := ∀ a : Finset α, T < a.card → coeff g a = 0

/-- A function of degree zero is constant. -/
theorem const_of_deg_zero {g : Finset α → ZMod 2} (hg : Deg g 0) (x : Finset α) :
    g x = g ∅ := by
  induction x using Finset.strongInduction with
  | H x ih =>
    by_cases hx : x = ∅
    · rw [hx]
    · have hpos : 0 < x.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hx)
      have h0 := hg x hpos
      have hsum : coeff g x = ∑ b ∈ x.powerset, (g ∅ + if b = x then g x + g ∅ else 0) := by
        refine Finset.sum_congr rfl ?_
        intro b hb
        rw [Finset.mem_powerset] at hb
        by_cases hbx : b = x
        · rw [ite_eq_left hbx, hbx, add_comm (g x), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        · rw [ite_eq_right hbx, add_zero]
          exact ih b (Finset.ssubset_iff_subset_ne.2 ⟨hb, hbx⟩)
      rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_powerset,
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_powerset.2 (Finset.Subset.refl x))] at h0
      have h2 : (2 ^ x.card) • g ∅ = 0 := by
        rw [nsmul_eq_mul]
        have : ((2 ^ x.card : ℕ) : ZMod 2) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).2 (dvd_pow_self 2 hpos.ne')
        rw [this, zero_mul]
      rw [h2, zero_add] at h0
      exact CharTwo.add_eq_zero.1 h0

/-- A step from degree `T` to degree `T'`: one function `f s` of a table for
each set `s` of at most `T` positions. On the table shifted by an address,
`f s` is the monomial of `s` up to a function of degree at most `T'`. -/
def IsStep (T T' : ℕ) (f : Finset α → Tab α → ZMod 2) : Prop :=
  ∀ s : Finset α, s.card ≤ T → ∀ (Y : Tab α) (a : Finset α), T' < a.card →
    ∑ b ∈ a.powerset, f s (Y + shift b) = if a = s then 1 else 0

variable [Fintype α]

/-- The answer of the server that holds the table `Y`: the step applied to
each monomial of `g`. -/
def kappa (f : Finset α → Tab α → ZMod 2) (g : Finset α → ZMod 2) (Y : Tab α) : ZMod 2 :=
  ∑ s : Finset α, coeff g s * f s Y

/-- The function that is left for the other servers. -/
def next (f : Finset α → Tab α → ZMod 2) (g : Finset α → ZMod 2) (Y : Tab α) :
    Finset α → ZMod 2 :=
  fun x => g x + kappa f g (Y + shift x)

/-- One level lowers the degree from `T` to `T'`. -/
theorem deg_next {T T' : ℕ} {f : Finset α → Tab α → ZMod 2} (hf : IsStep T T' f)
    {g : Finset α → ZMod 2} (hg : Deg g T) (Y : Tab α) : Deg (next f g Y) T' := by
  intro a ha
  have key : ∀ s : Finset α, ∑ b ∈ a.powerset, coeff g s * f s (Y + shift b) =
      if a = s then coeff g s else 0 := by
    intro s
    rw [← Finset.mul_sum]
    by_cases hs : s.card ≤ T
    · rw [hf s hs Y a ha]
      split_ifs <;> simp
    · rw [hg s (by omega)]
      simp
  calc coeff (next f g Y) a
      = ∑ b ∈ a.powerset, (g b + ∑ s : Finset α, coeff g s * f s (Y + shift b)) := rfl
    _ = coeff g a + ∑ s : Finset α, ∑ b ∈ a.powerset, coeff g s * f s (Y + shift b) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        rfl
    _ = coeff g a + coeff g a := by
        rw [Finset.sum_congr rfl (fun s _ => key s), Finset.sum_ite_eq]
        simp
    _ = 0 := CharTwo.add_self_eq_zero _

end Retrieval
end CDS
