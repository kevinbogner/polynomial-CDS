module

public import CDS.Averages

@[expose] public section

/-! Replacing the bad tapes. A tape is bad if the referee errs on it for some
authorized pair of inputs and some secret. If the correctness error is small
enough, most tapes are good. Both senders replace every bad tape by one fixed
good tape. Then the referee never errs on an authorized pair, and on every
pair the law of the transcript moves by at most the fraction of bad tapes. -/
noncomputable section

namespace CDS
open scoped BigOperators Classical
open Finset

/-- A larger event has a larger probability. -/
theorem mass_mono {R : Type} [Fintype R] {E F : R → Prop} {hE : DecidablePred E}
    {hF : DecidablePred F} (h : ∀ r, E r → F r) :
    mass (fun r => decide (E r)) true ≤ mass (fun r => decide (F r)) true := by
  simp_rw [mass_eq_avg]
  apply Finset.expect_le_expect
  intro r _
  by_cases hE : E r
  · simp [hE, h r hE]
  · by_cases hF : F r <;> simp [hE, hF]

/-- The union bound. -/
theorem mass_exists_le {R I : Type} [Fintype R] [Fintype I] (E : I → R → Prop)
    {hE : ∀ i, DecidablePred (E i)} {hex : DecidablePred fun r => ∃ i, E i r} :
    mass (fun r => decide (∃ i, E i r)) true ≤ ∑ i, mass (fun r => decide (E i r)) true := by
  simp_rw [mass_eq_avg]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro r _
  split_ifs with h
  · have h' : ∃ i, E i r := by simpa using h
    obtain ⟨i, hi⟩ := h'
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ i))
    · simp [hi]
    · split_ifs <;> norm_num
  · exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num

/-- Two functions of the tape that agree outside an event are at most the
probability of the event apart. -/
theorem distance_le_mass {R O : Type} [Fintype R] [Fintype O] (g h : R → O) (F : R → Prop)
    {hF : DecidablePred F} (himp : ∀ r, g r ≠ h r → F r) :
    distance g h ≤ mass (fun r => decide (F r)) true :=
  (distance_couple g h).trans (mass_mono himp)

variable {X Y R A B : Type}

/-- The tape is bad: the referee errs on it for some authorized pair and
some secret. -/
def Protocol.Bad (p : Protocol X Y R A B) (f : X → Y → Bool) (r : R) : Prop :=
  ∃ t : X × Y × Bit, f t.1 t.2.1 = true ∧
    p.decode t.1 t.2.1 (p.alice t.1 t.2.2 r) (p.bob t.2.1 r) ≠ t.2.2

/-- Both senders use the tape `t₀` in place of every bad tape. -/
def Protocol.replace (p : Protocol X Y R A B) (f : X → Y → Bool) (t₀ : R) :
    Protocol X Y R A B where
  alice x s r := p.alice x s (if p.Bad f r then t₀ else r)
  bob y r := p.bob y (if p.Bad f r then t₀ else r)
  decode := p.decode

/-- If both errors are at most `η` and `2 |X| |Y| η < 1`, a protocol with the
same tape and messages is always correct on the authorized pairs, and its
privacy error is at most `η + 2 (2 |X| |Y| η)`. -/
theorem Protocol.exists_replace [Fintype X] [Fintype Y] [Fintype R] [Nonempty R] [Fintype A]
    [Fintype B]
    (p : Protocol X Y R A B) (f : X → Y → Bool) (η : ℝ) (hη0 : 0 ≤ η)
    (hc : ∀ x y, f x y = true → ∀ s,
      mass (fun r => decide (p.decode x y (p.alice x s r) (p.bob y r) ≠ s)) true ≤ η)
    (hp : ∀ x y, f x y = false → distance (p.view x y 0) (p.view x y 1) ≤ η)
    (hη : 2 * ((Fintype.card X : ℝ) * Fintype.card Y) * η < 1) :
    ∃ q : Protocol X Y R A B,
      (∀ x y, f x y = true → ∀ s r, q.decode x y (q.alice x s r) (q.bob y r) = s) ∧
      ∀ x y, f x y = false → distance (q.view x y 1) (q.view x y 0) ≤
        η + 2 * (2 * ((Fintype.card X : ℝ) * Fintype.card Y) * η) := by
  obtain ⟨β, hβ⟩ : ∃ β, β = mass (fun r => decide (p.Bad f r)) true := ⟨_, rfl⟩
  have hbound : β ≤ 2 * ((Fintype.card X : ℝ) * Fintype.card Y) * η := by
    rw [hβ]
    calc mass (fun r => decide (p.Bad f r)) true
        ≤ ∑ t : X × Y × Bit, mass (fun r => decide (f t.1 t.2.1 = true ∧
          p.decode t.1 t.2.1 (p.alice t.1 t.2.2 r) (p.bob t.2.1 r) ≠ t.2.2)) true :=
        mass_exists_le _
      _ ≤ ∑ _t : X × Y × Bit, η := by
        apply Finset.sum_le_sum
        rintro ⟨x, y, s⟩ _
        by_cases hxy : f x y = true
        · exact (mass_mono fun r hr => hr.2).trans (hc x y hxy s)
        · refine le_trans (le_of_eq ?_) hη0
          rw [mass_eq_avg]
          simp [hxy]
      _ = 2 * ((Fintype.card X : ℝ) * Fintype.card Y) * η := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
          Fintype.card_prod, ZMod.card]
        push_cast
        ring
  have hβ1 : β < 1 := lt_of_le_of_lt hbound hη
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, ¬ p.Bad f t₀ := by
    by_contra hall
    push Not at hall
    have : β = 1 := by
      rw [hβ, mass_eq_avg]
      simp [hall]
    linarith
  have hfix : ∀ r, ¬ p.Bad f (if p.Bad f r then t₀ else r) := by
    intro r
    by_cases hr : p.Bad f r <;> simp [hr, ht₀]
  refine ⟨p.replace f t₀, ?_, ?_⟩
  · intro x y hxy s r
    by_contra hne
    exact hfix r ⟨(x, y, s), hxy, hne⟩
  · intro x y hxy
    have hclose (s : Bit) : distance ((p.replace f t₀).view x y s) (p.view x y s) ≤ β := by
      rw [hβ]
      refine distance_le_mass _ _ (p.Bad f) ?_
      intro r hr
      by_contra hbad
      apply hr
      unfold Protocol.view Protocol.replace
      simp only [hbad, ↓reduceIte]
    have h01 := hp x y hxy
    have h1 := hclose 1
    have h0 := hclose 0
    rw [distance_comm] at h0 h01
    refine (distance_triangle _ (p.view x y 1) _).trans ?_
    refine (add_le_add h1 ((distance_triangle _ (p.view x y 0) _).trans
      (add_le_add h01 h0))).trans ?_
    linarith

end CDS
