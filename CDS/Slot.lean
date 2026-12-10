module

public import CDS.Cycle
public import CDS.Tails

@[expose] public section

/-! One slot of the cycle protocol. The sites of the cycle are the servers of
a retrieval scheme. For a seed `β`, the site `K` receives the query
`qry K β` and answers the bit `ans K (qry K β)`. The tape of a slot holds a
hidden site, the query that this site receives, and the labels at the other
`m-1` free positions. Bob sends the seed. Alice fills the remaining label so that the
edge from the hidden site carries its answer (a pulse) or the opposite bit
(a background). -/
noncomputable section

namespace CDS.Slot
open scoped BigOperators Classical
open Finset

variable {m : ℕ} [NeZero m] {G : Type}

/-- The tape of one slot. -/
abbrev Tape (m : ℕ) (G : Type) := (Fin m × G) × (Fin (m - 1) → Bit)

/-- The answers of all sites for the seed `β`. -/
def answers (qry : Fin m → G ≃ G) (ans : Fin m → G → Bit) (β : G) : Fin m → Bit :=
  fun K => ans K (qry K β)

/-- The seed for which the hidden site receives the query on the tape. -/
def seed (qry : Fin m → G ≃ G) (ω : Tape m G) : G := (qry ω.1.1).symm ω.1.2

/-- The labeling that Alice sends. The edge from the hidden site carries the
answer of this site plus `e`: a pulse for `e = 0`, a background for `e = 1`. -/
def lab (ans : Fin m → G → Bit) (e : Bit) (ω : Tape m G) : Fin m → Bit :=
  Cycle.sample ω.1.1 (ans ω.1.1 ω.1.2 + e) ω.2

/-- What the referee sees of one slot. -/
def view (qry : Fin m → G ≃ G) (ans : Fin m → G → Bit) (e : Bit) (ω : Tape m G) :
    (Fin m → Bit) × G := (lab ans e ω, seed qry ω)

/-- A pulse slot closes. -/
def Hit (qry : Fin m → G ≃ G) (ans : Fin m → G → Bit) (ω : Tape m G) : Prop :=
  Cycle.Closes (answers qry ans (seed qry ω)) (lab ans 0 ω)

omit [NeZero m] in
theorem ans_eq (qry : Fin m → G ≃ G) (ans : Fin m → G → Bit) (ω : Tape m G) :
    ans ω.1.1 ω.1.2 = answers qry ans (seed qry ω) ω.1.1 := by
  unfold answers seed
  rw [Equiv.apply_symm_apply]

theorem label_of_view (qry : Fin m → G ≃ G) (ans : Fin m → G → Bit) (e : Bit) (ω : Tape m G)
    (w : Fin m → Bit) (β : G) (h : view qry ans e ω = (w, β)) :
    Cycle.sample ω.1.1 (answers qry ans β ω.1.1 + e) ω.2 = w := by
  unfold view at h
  have h1 := (Prod.mk.inj h).1
  have h2 := (Prod.mk.inj h).2
  subst h2
  rw [← ans_eq]
  exact h1

/-- The number of tapes of a slot that give the view `(w, β)`. -/
theorem view_count [Fintype G] (hm : 2 ≤ m) (qry : Fin m → G ≃ G) (ans : Fin m → G → Bit)
    (e : Bit) (w : Fin m → Bit) (β : G) :
    count (view qry ans e) (w, β) = Cycle.passes e (answers qry ans β) w := by
  rw [← Cycle.sum_sample_count hm e (answers qry ans β) w]
  have eq : {ω : Tape m G // view qry ans e ω = (w, β)} ≃
      Σ K : Fin m, {v : Fin (m - 1) → Bit // Cycle.sample K (answers qry ans β K + e) v = w} :=
    { toFun := fun ω => ⟨ω.1.1.1, ω.1.2, label_of_view qry ans e ω.1 w β ω.2⟩
      invFun := fun z => ⟨((z.1, qry z.1 β), z.2.1), by
        have hz := z.2.2
        unfold view lab seed
        simp only [Equiv.symm_apply_apply]
        exact congrArg (fun t => (t, β)) hz⟩
      left_inv := by
        rintro ⟨⟨⟨K, γ⟩, v⟩, h⟩
        apply Subtype.ext
        unfold view seed at h
        have h2 : (qry K).symm γ = β := (Prod.mk.inj h).2
        have h3 : qry K β = γ := by rw [← h2, Equiv.apply_symm_apply]
        simp [h3]
      right_inv := by
        rintro ⟨K, v, hv⟩
        rfl }
  unfold count
  rw [Nat.card_congr eq, Nat.card_sigma]

theorem view_mass [Fintype G] (hm : 2 ≤ m) (qry : Fin m → G ≃ G) (ans : Fin m → G → Bit)
    (e : Bit) (o : (Fin m → Bit) × G) :
    mass (view qry ans e) o =
      (Cycle.passes e (answers qry ans o.2) o.1 : ℝ) / Nat.card (Tape m G) := by
  obtain ⟨w, β⟩ := o
  have h := view_count hm qry ans e w β
  unfold count at h
  unfold mass
  rw [h]

/-- On a pair of inputs where the answers add up to one, no labeling closes,
so the law of a pulse slot is the law of a background slot times a ratio
between `0` and `m - 1`. -/
theorem ratio [Fintype G] (hm : 2 ≤ m) (qry : Fin m → G ≃ G) (ans : Fin m → G → Bit)
    (hno : ∀ β, ∑ K, answers qry ans β K = 1) :
    ∃ L : (Fin m → Bit) × G → ℝ, (∀ o, 0 ≤ L o) ∧ (∀ o, L o ≤ (m : ℝ) - 1) ∧
      ∀ o, mass (view qry ans 0) o = L o * mass (view qry ans 1) o := by
  have hpos : ∀ o : (Fin m → Bit) × G, 1 ≤ Cycle.passes 1 (answers qry ans o.2) o.1 := by
    intro o
    apply Cycle.passes_pos
    intro hc
    have hsum := Cycle.closes_sum hc
    rw [hno] at hsum
    exact absurd hsum (by decide)
  refine ⟨fun o => (Cycle.passes 0 (answers qry ans o.2) o.1 : ℝ) /
    Cycle.passes 1 (answers qry ans o.2) o.1, ?_, ?_, ?_⟩
  · intro o
    positivity
  · intro o
    have h1 := hpos o
    have h2 := Cycle.passes_add (answers qry ans o.2) o.1
    have h3 : Cycle.passes 0 (answers qry ans o.2) o.1 + 1 ≤ m := by omega
    have hg : (Cycle.passes 0 (answers qry ans o.2) o.1 : ℝ) ≤ (m : ℝ) - 1 := by
      have h4 : ((Cycle.passes 0 (answers qry ans o.2) o.1 + 1 : ℕ) : ℝ) ≤ m := by
        exact_mod_cast h3
      push_cast at h4
      linarith
    have hh : (1 : ℝ) ≤ Cycle.passes 1 (answers qry ans o.2) o.1 := by exact_mod_cast h1
    exact (div_le_self (Nat.cast_nonneg _) hh).trans hg
  · intro o
    dsimp only
    rw [view_mass hm, view_mass hm]
    have hh : (Cycle.passes 1 (answers qry ans o.2) o.1 : ℝ) ≠ 0 := by
      have h1 := hpos o
      positivity
    generalize (Cycle.passes 0 (answers qry ans o.2) o.1 : ℝ) = g
    generalize (Cycle.passes 1 (answers qry ans o.2) o.1 : ℝ) = h at hh
    generalize (Nat.card (Tape m G) : ℝ) = N
    field_simp [hh]

/-- A background slot never closes. -/
theorem not_closes_background (hm : 2 ≤ m) (qry : Fin m → G ≃ G) (ans : Fin m → G → Bit)
    (ω : Tape m G) : ¬ Cycle.Closes (answers qry ans (seed qry ω)) (lab ans 1 ω) := by
  unfold lab
  rw [ans_eq qry ans ω]
  exact Cycle.not_closes_label hm _ _ _

/-- The two closing labelings each have one preimage among the `2^(m-1)` free labelings. -/
theorem hit_prob_exact [Fintype G] [Nonempty G] (hm : 2 ≤ m)
    (qry : Fin m → G ≃ G) (ans : Fin m → G → Bit)
    (hyes : ∀ β, ∑ K, answers qry ans β K = 0) :
    prob (Hit qry ans) = 4 / (2 : ℝ)^m := by
  rw [prob_eq_avg, avg_prod]
  refine (Finset.expect_congr rfl fun u _ => ?_).trans (Fintype.expect_const _)
  let a := answers qry ans ((qry u.1).symm u.2)
  have he : ans u.1 u.2 = a u.1 := by simp [a, answers]
  change (𝔼 v : Fin (m-1) → Bit, if Cycle.Closes a (Cycle.sample u.1 (ans u.1 u.2 + 0) v)
    then (1:ℝ) else 0) = _
  rw [he, add_zero, ← prob_eq_avg]
  let e := Cycle.sampleEquiv hm u.1 (a u.1)
  have eqv : {v : Fin (m-1) → Bit // Cycle.Closes a (Cycle.sample u.1 (a u.1) v)} ≃
      {w : Fin m → Bit // Cycle.Closes a w} := {
    toFun := fun v => ⟨(e v.1).1,v.2⟩
    invFun := fun w => ⟨e.symm ⟨w.1,w.2 u.1⟩, by
      change Cycle.Closes a (e (e.symm ⟨w.1,w.2 u.1⟩)).val
      rw [e.apply_symm_apply]; exact w.2⟩
    left_inv := fun v => Subtype.ext (e.symm_apply_apply v.1)
    right_inv := fun w => by
      apply Subtype.ext
      change (e (e.symm ⟨w.val,w.property u.1⟩)).val = w.val
      rw [e.apply_symm_apply] }
  have card := Nat.card_congr (eqv.trans (Cycle.closingEquiv (hyes _)))
  unfold prob mass
  simp only [decide_eq_true_eq]
  rw [card]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow,
    Nat.cast_ofNat]
  have hpow : (2:ℝ)^m = 2^(m-1)*2 := by rw [← pow_succ]; congr 1; omega
  rw [hpow]; field_simp; ring

end CDS.Slot
