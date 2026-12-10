module

public import CDS.Cube

@[expose] public section

/-! Retrieval schemes for functions of bounded degree. Each server answers
one bit, and the answers add up to the value of the function at the address.
One server suffices for degree zero. A step from degree `T` to degree `T'`
turns a scheme for degree `T'` into a scheme for degree `T` with one more
server and one more table in the seed. -/

namespace CDS
namespace Retrieval

/-- A scheme for the functions of degree at most `T` with servers `S` and
seeds `G`. For the address `x` and the seed `β`, the server `t` receives
`query x t β`. For each address and server this is a bijection of the seeds.
The answers add up to the value of the function at the address. -/
structure DegScheme (α : Type) [DecidableEq α] (T : ℕ) (S G : Type) [Fintype S] where
  query : Finset α → S → G ≃ G
  answer : (Finset α → ZMod 2) → S → G → ZMod 2
  parity : ∀ g, Deg g T → ∀ x β, ∑ t, answer g t (query x t β) = g x

variable {α : Type} [DecidableEq α]

/-- Every server before the terminal one receives the seed with its own
table translated by the vector of monomial evaluations. The terminal query is
the unmodified seed. The answer uses only the prefix through that server. -/
def queryAt {R : ℕ} (x : Finset α) (i : Fin (R+1)) :
    (Fin R → Tab α) ≃ (Fin R → Tab α) :=
  Equiv.addRight (fun j => if j.val = i.val then shift x else 0)

structure PrefixAnswers (α : Type) [DecidableEq α] (T R : ℕ) where
  answer : (Finset α → ZMod 2) → Fin (R+1) → (Fin R → Tab α) → ZMod 2
  uses_prefix : ∀ g i Y Z, (∀ j : Fin R, j.val ≤ i.val → Y j = Z j) → answer g i Y = answer g i Z
  parity : ∀ g, Deg g T → ∀ x Y, ∑ i, answer g i (queryAt x i Y) = g x

def PrefixAnswers.toScheme {T R : ℕ} (p : PrefixAnswers α T R) :
    DegScheme α T (Fin (R+1)) (Fin R → Tab α) :=
  ⟨queryAt, p.answer, p.parity⟩

/-- One server suffices for degree zero. It answers the constant. -/
def PrefixAnswers.base : PrefixAnswers α 0 0 where
  answer g _ _ := g ∅
  uses_prefix _ _ _ _ _ := rfl
  parity g hg x _ := by
    simpa using (const_of_deg_zero hg x).symm

variable [Fintype α]

/-- The first answer uses only the first table. The other servers recurse on
the remaining tables for the function left after the degree-reduction step. -/
def PrefixAnswers.step {T T' R : ℕ} {f : Finset α → Tab α → ZMod 2} (hf : IsStep T T' f)
    (p : PrefixAnswers α T' R) : PrefixAnswers α T (R+1) where
  answer g i Y := Fin.cases (kappa f g (Y 0))
    (fun j => p.answer (next f g (Y 0)) j (Fin.tail Y)) i
  uses_prefix g i Y Z h := by
    obtain h₀ := h 0 (Nat.zero_le _)
    induction i using Fin.cases with
    | zero => simp [h₀]
    | succ i =>
      simp only [Fin.cases_succ, h₀]
      apply p.uses_prefix
      intro j hj
      exact h j.succ (Nat.succ_le_succ hj)
  parity g hg x Y := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
    have hhead : queryAt x (0 : Fin (R+2)) Y 0 = Y 0 + shift x := by simp [queryAt]
    have hprefix (i : Fin (R+1)) : queryAt x i.succ Y 0 = Y 0 := by simp [queryAt]
    have htail (i : Fin (R+1)) : Fin.tail (queryAt x i.succ Y) = queryAt x i (Fin.tail Y) := by
      funext j
      simp [Fin.tail, queryAt]
    simp only [hhead, hprefix, htail, p.parity (next f g (Y 0)) (deg_next hf hg (Y 0))]
    change kappa f g (Y 0 + shift x) + (g x + kappa f g (Y 0 + shift x)) = g x
    rw [add_comm (g x), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Existence of the `R+1` ordered answer functions for degree `T`. -/
def Sch (α : Type) [DecidableEq α] (T R : ℕ) : Prop := Nonempty (PrefixAnswers α T R)

omit [Fintype α] in
theorem Sch.zero : Sch α 0 0 := ⟨PrefixAnswers.base⟩

theorem Sch.succ {T T' R : ℕ} {f : Finset α → Tab α → ZMod 2} (hf : IsStep T T' f)
    (h : Sch α T' R) : Sch α T (R + 1) :=
  h.elim fun p => ⟨p.step hf⟩

end Retrieval
end CDS
