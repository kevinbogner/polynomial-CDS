module

public import CDS.Counting

@[expose] public section

/-! The centre step. Fix a set `s` of positions, a position `o` of `s` and a
number `h` with `8 h ≤ |s|`. A centre is a set `c` with `o ∈ c ⊆ s` and at
most `h` elements. For a centre and nonzero coefficients `v`, each row `q` of
`s` outside the centre has a form `psi`, a sum of entries of the row `q` of
the table at the columns of the centre. The function `fc` of the centre adds
the products of these forms over all nonzero `v`, and `centreStep` adds `fc`
over a family of centres. On the table shifted by an address, `centreStep` is
the monomial of `s` up to a function of degree at most `|s| - h`
(`coeff_centreStep`). So there is a step from degree `T` to `T - T / 8`
(`exists_step`). -/

namespace CDS
namespace Retrieval
open Finset

variable {α : Type} {h : ℕ}

/-- The combination of the `h` layers of the code `A` with the coefficients
`v`. -/
def lin (A : α → Fin h → α → ZMod 2) (v : Fin h → ZMod 2) (q p : α) : ZMod 2 :=
  ∑ l, v l * A q l p

theorem lin_zero (A : α → Fin h → α → ZMod 2) (q p : α) : lin A 0 q p = 0 := by
  simp [lin]

theorem lin_add (A : α → Fin h → α → ZMod 2) (v u : Fin h → ZMod 2) (q p : α) :
    lin A (v + u) q p = lin A v q p + lin A u q p := by
  simp [lin, add_mul, sum_add_distrib]

/-- The form of the row `q`: the entry at the column `o` plus a combination
of the sums of the entries at `p` and `o` for the columns `p` of `γ`. -/
def psi (o : α) (γ : Finset α) (A : α → Fin h → α → ZMod 2) (v : Fin h → ZMod 2) (q : α)
    (Z : Tab α) : ZMod 2 :=
  entry Z q o + ∑ p ∈ γ, lin A v q p * (entry Z q p + entry Z q o)

theorem psi_zero (o : α) (γ : Finset α) (A : α → Fin h → α → ZMod 2) (q : α) (Z : Tab α) :
    psi o γ A 0 q Z = entry Z q o := by
  simp [psi, lin_zero]

variable [DecidableEq α]

/-- The products of the forms of fewer than `h` rows, added over the nonzero
coefficients, give the product of the entries at the column `o`. Some nonzero
vector `u` of coefficients changes none of these forms when it is added, so
the sum over all coefficients vanishes in pairs, and the zero coefficients
give the product of the entries. -/
theorem sum_prod_psi (o : α) (γ : Finset α) (A : α → Fin h → α → ZMod 2) (Y : Tab α)
    (r : Finset α) (hr : r.card < h) :
    ∑ v ∈ (univ : Finset (Fin h → ZMod 2)).erase 0, ∏ q ∈ r, psi o γ A v q Y =
      ∏ q ∈ r, entry Y q o := by
  obtain ⟨u, hu, hpsi⟩ : ∃ u : Fin h → ZMod 2, u ≠ 0 ∧
      ∀ q ∈ r, ∀ v, psi o γ A (v + u) q Y = psi o γ A v q Y := by
    have hcard : Fintype.card (r → ZMod 2) < Fintype.card (Fin h → ZMod 2) := by
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_fin]
      exact Nat.pow_lt_pow_right (by norm_num) hr
    obtain ⟨v1, v2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun (v : Fin h → ZMod 2) (q : r) => ∑ p ∈ γ, lin A v q p * (entry Y q p + entry Y q o)) hcard
    refine ⟨v1 + v2, ?_, ?_⟩
    · intro h0
      apply hne
      funext l
      exact CharTwo.add_eq_zero.1 (congrFun h0 l)
    · intro q hq v
      have hq' : ∑ p ∈ γ, lin A v1 q p * (entry Y q p + entry Y q o) =
          ∑ p ∈ γ, lin A v2 q p * (entry Y q p + entry Y q o) := congrFun heq ⟨q, hq⟩
      unfold psi
      simp only [lin_add, add_mul, sum_add_distrib]
      rw [hq', CharTwo.add_self_eq_zero, add_zero]
  have hall : ∑ v : Fin h → ZMod 2, ∏ q ∈ r, psi o γ A v q Y = 0 := by
    refine sum_involution (fun v _ => v + u) ?_ ?_ ?_ ?_
    · intro v _
      rw [prod_congr rfl (fun q hq => hpsi q hq v)]
      exact CharTwo.add_self_eq_zero _
    · intro v _ _ heq
      apply hu
      funext l
      have hl := congrFun heq l
      simpa using hl
    · intro v _
      exact mem_univ _
    · intro v _
      funext l
      simp only [Pi.add_apply]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [← add_sum_erase _ _ (mem_univ (0 : Fin h → ZMod 2))] at hall
  rw [← CharTwo.add_eq_zero.1 hall]
  exact prod_congr rfl fun q _ => psi_zero o γ A q Y

/-- The form of the row `q` in the bits of an address. -/
def form (o : α) (γ : Finset α) (A : α → Fin h → α → ZMod 2) (v : Fin h → ZMod 2) (q : α)
    (b : Finset α) : ZMod 2 :=
  ind b o + ∑ p ∈ γ, lin A v q p * (ind b p + ind b o)

/-- On the table shifted by an address, the form of the row `q` changes by
the bit of `q` times the form in the bits of the address. -/
theorem psi_shift (o : α) (γ : Finset α) (A : α → Fin h → α → ZMod 2) (v : Fin h → ZMod 2)
    (q : α) (Y : Tab α) (b : Finset α) :
    psi o γ A v q (Y + shift b) = psi o γ A v q Y + ind b q * form o γ A v q b := by
  unfold psi form
  simp only [add_shift_apply]
  rw [mul_add, mul_sum, add_add_add_comm, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  ring

/-- The code property for the rows `ρ` and the columns `γ`. For nonzero
coefficients `v` and a vector `m` that is nonzero on `γ`, each of the two
values occurs at a row of `ρ` outside any given set of fewer than `h` rows. -/
def CodeProp (ρ γ : Finset α) (h : ℕ) (A : α → Fin h → α → ZMod 2) : Prop :=
  ∀ v : Fin h → ZMod 2, v ≠ 0 → ∀ m : α → ZMod 2, (∃ p ∈ γ, m p ≠ 0) →
    ∀ r : Finset α, r.card < h → ∀ e : ZMod 2,
      ∃ q ∈ ρ \ r, ∑ p ∈ γ, lin A v q p * m p = e

/-- A code with the code property exists for fewer than `h` columns and at
least `7 h` rows. -/
theorem exists_codeProp (ρ γ : Finset α) (h : ℕ) (hγ : γ.card < h) (hρ : 7 * h ≤ ρ.card) :
    ∃ A : α → Fin h → α → ZMod 2, CodeProp ρ γ h A := by
  obtain ⟨A', hA'⟩ := exists_code (ι := ρ) (J := γ) (h := h)
    (by rw [Fintype.card_coe]; exact hγ) (by rw [Fintype.card_coe]; exact hρ)
  refine ⟨fun q l p =>
    if hq : q ∈ ρ then if hp : p ∈ γ then A' ⟨q, hq⟩ l ⟨p, hp⟩ else 0 else 0, ?_⟩
  intro v hv m hm r hr e
  obtain ⟨p0, hp0, hmp0⟩ := hm
  have hm' : (fun p : γ => m p) ≠ 0 := fun h0 => hmp0 (congrFun h0 ⟨p0, hp0⟩)
  have hcard := hA' v hv _ hm' e
  have hlt : r.card < ((univ.filter fun q : ρ =>
      rowValue A' v (fun p : γ => m p) q = e).map (Function.Embedding.subtype _)).card := by
    rw [card_map]
    omega
  obtain ⟨q, hq, hqr⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨q', hq', rfl⟩ := mem_map.1 hq
  refine ⟨q', mem_sdiff.2 ⟨q'.2, hqr⟩, ?_⟩
  rw [← (mem_filter.1 hq').2]
  unfold rowValue lin
  rw [← sum_coe_sort γ]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun l _ => ?_
  simp [q'.2, p.2]

/-- For a centre `c` and a set `r` of fewer than `h` rows outside it, the
bits and forms of the other rows multiply to the monomial of `s \ r`. -/
theorem prod_ind_form (s c : Finset α) (o : α) (hc : c ⊆ s) (ho : o ∈ c)
    (A : α → Fin h → α → ZMod 2) (hA : CodeProp (s \ c) (c.erase o) h A)
    (v : Fin h → ZMod 2) (hv : v ≠ 0) (r : Finset α) (hr : r ⊆ s \ c) (hrh : r.card < h)
    (hne : r.card < (s \ c).card) (b : Finset α) :
    ∏ q ∈ (s \ c) \ r, (ind b q * form o (c.erase o) A v q b) = ∏ p ∈ s \ r, ind b p := by
  rw [prod_ind]
  have hcsr : c ⊆ s \ r := fun p hp =>
    mem_sdiff.2 ⟨hc hp, fun hpr => (mem_sdiff.1 (hr hpr)).2 hp⟩
  by_cases hsub : s \ r ⊆ b
  · rw [ite_eq_left hsub]
    refine prod_eq_one fun q hq => ?_
    have hqb : q ∈ b :=
      hsub (mem_sdiff.2 ⟨(mem_sdiff.1 (mem_sdiff.1 hq).1).1, (mem_sdiff.1 hq).2⟩)
    have hob : ind b o = 1 := ind_eq_one.2 (hsub (hcsr ho))
    have hform : form o (c.erase o) A v q b = 1 := by
      unfold form
      rw [hob, sum_eq_zero, add_zero]
      intro p hp
      rw [ind_eq_one.2 (hsub (hcsr (mem_of_mem_erase hp))), CharTwo.add_self_eq_zero,
        mul_zero]
    rw [ind_eq_one.2 hqb, hform, mul_one]
  · rw [ite_eq_right hsub]
    obtain ⟨p0, hp0, hp0b⟩ := not_subset.1 hsub
    by_cases hp0c : p0 ∈ c
    · -- the position `p0` is in the centre: a form vanishes
      obtain ⟨q, hq, hq0⟩ : ∃ q ∈ (s \ c) \ r, form o (c.erase o) A v q b = 0 := by
        by_cases hm : ∃ p ∈ c.erase o, ind b p + ind b o ≠ 0
        · obtain ⟨q, hq, hval⟩ := hA v hv (fun p => ind b p + ind b o) hm r hrh (ind b o)
          refine ⟨q, hq, ?_⟩
          unfold form
          rw [hval]
          exact CharTwo.add_self_eq_zero _
        · push Not at hm
          have hob : ind b o = 0 := by
            by_contra hne0
            have ho1 : ind b o = 1 := (zmod2_cases _).resolve_left hne0
            apply hp0b
            by_cases hpo : p0 = o
            · rw [hpo]
              exact ind_eq_one.1 ho1
            · have hp := hm p0 (mem_erase.2 ⟨hpo, hp0c⟩)
              rw [ho1] at hp
              exact ind_eq_one.1 (CharTwo.add_eq_zero.1 hp)
          obtain ⟨q, hq⟩ : ((s \ c) \ r).Nonempty := by
            rw [← card_pos, card_sdiff_of_subset hr]
            omega
          refine ⟨q, hq, ?_⟩
          unfold form
          rw [sum_eq_zero (fun p hp => by rw [hm p hp, mul_zero]), add_zero]
          exact hob
      exact prod_eq_zero hq (by rw [hq0, mul_zero])
    · -- the position `p0` is a row: its bit is a factor
      have hq : p0 ∈ (s \ c) \ r :=
        mem_sdiff.2 ⟨mem_sdiff.2 ⟨(mem_sdiff.1 hp0).1, hp0c⟩, (mem_sdiff.1 hp0).2⟩
      exact prod_eq_zero hq (by rw [ind_eq_zero.2 hp0b, zero_mul])

/-- If the address has more positions than `s \ r`, the bits and forms of the
rows outside `r` have no coefficient at the address. -/
theorem sum_powerset_prod_form (s c : Finset α) (o : α) (hc : c ⊆ s) (ho : o ∈ c)
    (A : α → Fin h → α → ZMod 2) (v : Fin h → ZMod 2) (r : Finset α) (hr : r ⊆ s \ c)
    (a : Finset α) (ha : (s \ r).card < a.card) :
    ∑ b ∈ a.powerset, ∏ q ∈ (s \ c) \ r, (ind b q * form o (c.erase o) A v q b) = 0 := by
  obtain ⟨q0, hq0a, hq0⟩ := exists_mem_notMem_of_card_lt_card ha
  have hcsr : c ⊆ s \ r := fun p hp =>
    mem_sdiff.2 ⟨hc hp, fun hpr => (mem_sdiff.1 (hr hpr)).2 hp⟩
  refine sum_powerset_pair hq0a _ fun b => ?_
  refine prod_congr rfl fun q hq => ?_
  have hqne : q ≠ q0 := by
    rintro rfl
    exact hq0 (mem_sdiff.2 ⟨(mem_sdiff.1 (mem_sdiff.1 hq).1).1, (mem_sdiff.1 hq).2⟩)
  have hone : ∀ p ∈ c, ind (insert q0 b) p = ind (b.erase q0) p := by
    intro p hp
    refine ind_insert_erase ?_ b
    rintro rfl
    exact hq0 (hcsr hp)
  unfold form
  rw [ind_insert_erase hqne b, hone o ho]
  congr 2
  refine sum_congr rfl fun p hp => ?_
  rw [hone p (mem_of_mem_erase hp)]

/-- The function of the centre `c`: the products of the forms of the rows of
`s` outside the centre, added over the nonzero coefficients. -/
def fc (s : Finset α) (o : α) (c : Finset α) (A : α → Fin h → α → ZMod 2) (Z : Tab α) :
    ZMod 2 :=
  ∑ v ∈ (univ : Finset (Fin h → ZMod 2)).erase 0, ∏ q ∈ s \ c, psi o (c.erase o) A v q Z

/-- The coefficients of the function of a centre at the sets `a` with
`|s| < |a| + h`. -/
theorem coeff_fc (s c : Finset α) (o : α) (hc : c ⊆ s) (ho : o ∈ c)
    (A : α → Fin h → α → ZMod 2) (hA : CodeProp (s \ c) (c.erase o) h A)
    (hρ : h ≤ (s \ c).card) (Y : Tab α) (a : Finset α) (ha : s.card < a.card + h) :
    ∑ b ∈ a.powerset, fc s o c A (Y + shift b) =
      if a ⊆ s ∧ s \ a ⊆ s \ c then ∏ q ∈ s \ a, entry Y q o else 0 := by
  have expand : ∀ b : Finset α, fc s o c A (Y + shift b) =
      ∑ v ∈ (univ : Finset (Fin h → ZMod 2)).erase 0, ∑ r ∈ (s \ c).powerset,
        (∏ q ∈ r, psi o (c.erase o) A v q Y) *
          ∏ q ∈ (s \ c) \ r, (ind b q * form o (c.erase o) A v q b) := by
    intro b
    unfold fc
    refine sum_congr rfl fun v _ => ?_
    rw [← prod_add]
    exact prod_congr rfl fun q _ => psi_shift o (c.erase o) A v q Y b
  rw [sum_congr rfl (fun b _ => expand b), sum_comm]
  have inner : ∀ v ∈ (univ : Finset (Fin h → ZMod 2)).erase 0,
      ∑ b ∈ a.powerset, ∑ r ∈ (s \ c).powerset,
        (∏ q ∈ r, psi o (c.erase o) A v q Y) *
          ∏ q ∈ (s \ c) \ r, (ind b q * form o (c.erase o) A v q b) =
      ∑ r ∈ (s \ c).powerset, (if r.card < h ∧ s \ r = a then (1 : ZMod 2) else 0) *
        ∏ q ∈ r, psi o (c.erase o) A v q Y := by
    intro v hv
    have hv0 : v ≠ 0 := (mem_erase.1 hv).1
    rw [sum_comm]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_powerset] at hr
    rw [← mul_sum, mul_comm]
    congr 1
    by_cases hrh : r.card < h
    · rw [sum_congr rfl (fun b _ =>
        prod_ind_form s c o hc ho A hA v hv0 r hr hrh (by omega) b), sum_powerset_prod_ind]
      simp [hrh]
    · have hlt : (s \ r).card < a.card := by
        have hle := card_le_card (hr.trans sdiff_subset)
        rw [card_sdiff_of_subset (hr.trans sdiff_subset)]
        omega
      rw [sum_powerset_prod_form s c o hc ho A v r hr a hlt]
      simp [hrh]
  rw [sum_congr rfl inner, sum_comm]
  have outer : ∀ r ∈ (s \ c).powerset, ∑ v ∈ (univ : Finset (Fin h → ZMod 2)).erase 0,
      (if r.card < h ∧ s \ r = a then (1 : ZMod 2) else 0) *
        ∏ q ∈ r, psi o (c.erase o) A v q Y =
      if r = s \ a then (if a ⊆ s then ∏ q ∈ s \ a, entry Y q o else 0) else 0 := by
    intro r hr
    rw [mem_powerset] at hr
    have hrs : r ⊆ s := hr.trans sdiff_subset
    rw [← mul_sum]
    by_cases hcond : r.card < h ∧ s \ r = a
    · obtain ⟨hrh, hsr⟩ := hcond
      have has : a ⊆ s := by
        rw [← hsr]
        exact sdiff_subset
      have hra : r = s \ a := by
        rw [← hsr, Finset.sdiff_sdiff_eq_self hrs]
      rw [ite_eq_left ⟨hrh, hsr⟩, one_mul, sum_prod_psi o (c.erase o) A Y r hrh,
        ite_eq_left hra, ite_eq_left has, hra]
    · rw [ite_eq_right hcond, zero_mul]
      by_cases hra : r = s \ a
      · by_cases has : a ⊆ s
        · exfalso
          apply hcond
          rw [hra]
          refine ⟨?_, Finset.sdiff_sdiff_eq_self has⟩
          have hle := card_le_card has
          rw [card_sdiff_of_subset has]
          omega
        · rw [ite_eq_left hra, ite_eq_right has]
      · rw [ite_eq_right hra]
  rw [sum_congr rfl outer, sum_ite_eq']
  simp only [mem_powerset]
  by_cases h1 : a ⊆ s <;> by_cases h2 : s \ a ⊆ s \ c <;> simp [h1, h2]

/-- The step for the set `s`: the functions of the centres `insert o S'`,
each counted once for every set `S` of fewer than `h` positions of `s` other
than `o` that contains `S'`. -/
def centreStep (s : Finset α) (o : α) (h : ℕ) (A : Finset α → α → Fin h → α → ZMod 2)
    (Z : Tab α) : ZMod 2 :=
  ∑ S ∈ (s.erase o).powerset.filter (fun S => S.card < h), ∑ S' ∈ S.powerset,
    fc s o (insert o S') (A (insert o S')) Z

/-- The centres that avoid a set `d` of fewer than `h` positions are counted
an even number of times, unless `d` is empty. -/
theorem count_centres (s : Finset α) (o : α) (h : ℕ) (d : Finset α) (hd : d ⊆ s)
    (hdh : d.card < h) :
    ∑ S ∈ (s.erase o).powerset.filter (fun S => S.card < h), ∑ S' ∈ S.powerset,
      (if d ⊆ s \ insert o S' then (1 : ZMod 2) else 0) = if d = ∅ then 1 else 0 := by
  by_cases hod : o ∈ d
  · have hd0 : d ≠ ∅ := ne_empty_of_mem hod
    rw [ite_eq_right hd0]
    refine sum_eq_zero fun S _ => sum_eq_zero fun S' _ => ?_
    rw [ite_eq_right]
    intro hsub
    exact (mem_sdiff.1 (hsub hod)).2 (mem_insert_self o S')
  · have hiff : ∀ S' : Finset α, d ⊆ s \ insert o S' ↔ Disjoint d S' := by
      intro S'
      constructor
      · intro hsub
        rw [disjoint_left]
        intro p hp hpS
        exact (mem_sdiff.1 (hsub hp)).2 (mem_insert_of_mem hpS)
      · intro hdis p hp
        refine mem_sdiff.2 ⟨hd hp, ?_⟩
        rw [mem_insert]
        rintro (rfl | hpS)
        · exact hod hp
        · exact disjoint_left.1 hdis hp hpS
    have inner : ∀ S : Finset α,
        ∑ S' ∈ S.powerset, (if d ⊆ s \ insert o S' then (1 : ZMod 2) else 0) =
          if S ⊆ d then 1 else 0 := by
      intro S
      simp only [hiff]
      by_cases hS : S ⊆ d
      · rw [ite_eq_left hS, sum_eq_single ∅]
        · simp
        · intro S' hS' hne
          rw [mem_powerset] at hS'
          rw [ite_eq_right]
          intro hdis
          apply hne
          rw [← subset_empty]
          intro p hp
          exact absurd hp (disjoint_left.1 hdis (hS (hS' hp)))
        · intro hmem
          exact absurd (empty_mem_powerset S) hmem
      · rw [ite_eq_right hS]
        obtain ⟨q, hqS, hqd⟩ := not_subset.1 hS
        refine sum_powerset_pair hqS _ fun S' => ?_
        have hq : Disjoint d (insert q S') ↔ Disjoint d (S'.erase q) := by
          simp only [disjoint_left, mem_insert, mem_erase]
          constructor
          · intro hx p hp hp'
            exact hx hp (Or.inr hp'.2)
          · intro hx p hp hp'
            rcases hp' with rfl | hp'
            · exact hqd hp
            · exact hx hp ⟨fun hpq => hqd (hpq ▸ hp), hp'⟩
        simp only [hq]
    rw [sum_congr rfl (fun S _ => inner S), ← sum_filter, filter_filter]
    have hset : (s.erase o).powerset.filter (fun S => S.card < h ∧ S ⊆ d) = d.powerset := by
      ext S
      simp only [mem_filter, mem_powerset]
      constructor
      · exact fun hS => hS.2.2
      · intro hS
        refine ⟨fun p hp => mem_erase.2 ⟨?_, hd (hS hp)⟩, (card_le_card hS).trans_lt hdh, hS⟩
        rintro rfl
        exact hod (hS hp)
    rw [hset, sum_const, card_powerset, nsmul_eq_mul, mul_one]
    by_cases hd0 : d = ∅
    · simp [hd0]
    · have hpos : 0 < d.card := card_pos.2 (nonempty_iff_ne_empty.2 hd0)
      rw [ite_eq_right hd0]
      exact (ZMod.natCast_eq_zero_iff _ _).2 (dvd_pow_self 2 hpos.ne')

/-- On the table shifted by an address, the step for `s` has the coefficient
one at `s` and zero at every other set `a` with `|s| < |a| + h`. -/
theorem coeff_centreStep (s : Finset α) (o : α) (ho : o ∈ s) (h : ℕ) (h8 : 8 * h ≤ s.card)
    (A : Finset α → α → Fin h → α → ZMod 2)
    (hA : ∀ S' : Finset α, S' ⊆ s.erase o → S'.card < h →
      CodeProp (s \ insert o S') S' h (A (insert o S')))
    (Y : Tab α) (a : Finset α) (ha : s.card < a.card + h) :
    ∑ b ∈ a.powerset, centreStep s o h A (Y + shift b) = if a = s then 1 else 0 := by
  unfold centreStep
  rw [sum_comm]
  have step : ∀ S ∈ (s.erase o).powerset.filter (fun S => S.card < h),
      ∑ b ∈ a.powerset, ∑ S' ∈ S.powerset,
        fc s o (insert o S') (A (insert o S')) (Y + shift b) =
      ∑ S' ∈ S.powerset,
        if a ⊆ s ∧ s \ a ⊆ s \ insert o S' then ∏ q ∈ s \ a, entry Y q o else 0 := by
    intro S hS
    obtain ⟨hSE, hSh⟩ := mem_filter.1 hS
    rw [mem_powerset] at hSE
    rw [sum_comm]
    refine sum_congr rfl fun S' hS' => ?_
    rw [mem_powerset] at hS'
    have hS'E : S' ⊆ s.erase o := hS'.trans hSE
    have hS'h : S'.card < h := (card_le_card hS').trans_lt hSh
    have hoS' : o ∉ S' := fun hmem => (mem_erase.1 (hS'E hmem)).1 rfl
    have hc : insert o S' ⊆ s := insert_subset ho (hS'E.trans (erase_subset o s))
    have hcode : CodeProp (s \ insert o S') ((insert o S').erase o) h (A (insert o S')) := by
      rw [erase_insert hoS']
      exact hA S' hS'E hS'h
    have hρ : h ≤ (s \ insert o S').card := by
      rw [card_sdiff_of_subset hc, card_insert_of_notMem hoS']
      omega
    exact coeff_fc s (insert o S') o hc (mem_insert_self o S') _ hcode hρ Y a ha
  rw [sum_congr rfl step]
  by_cases has : a ⊆ s
  · have hd : (s \ a).card < h := by
      have hle := card_le_card has
      rw [card_sdiff_of_subset has]
      omega
    have hcount := count_centres s o h (s \ a) sdiff_subset hd
    have pull : ∀ S ∈ (s.erase o).powerset.filter (fun S => S.card < h),
        ∑ S' ∈ S.powerset,
          (if a ⊆ s ∧ s \ a ⊆ s \ insert o S' then ∏ q ∈ s \ a, entry Y q o else 0) =
        (∑ S' ∈ S.powerset, if s \ a ⊆ s \ insert o S' then (1 : ZMod 2) else 0) *
          ∏ q ∈ s \ a, entry Y q o := by
      intro S _
      rw [sum_mul]
      refine sum_congr rfl fun S' _ => ?_
      by_cases hx : s \ a ⊆ s \ insert o S' <;> simp [has, hx]
    rw [sum_congr rfl pull, ← sum_mul, hcount]
    by_cases hd0 : s \ a = ∅
    · have heq : a = s := Subset.antisymm has (sdiff_eq_empty_iff_subset.1 hd0)
      rw [ite_eq_left hd0, ite_eq_left heq, hd0, prod_empty, mul_one]
    · have hne : a ≠ s := by
        rintro rfl
        exact hd0 (Finset.sdiff_self a)
      rw [ite_eq_right hd0, ite_eq_right hne, zero_mul]
  · have hne : a ≠ s := by
      rintro rfl
      exact has (Subset.refl a)
    rw [ite_eq_right hne]
    refine sum_eq_zero fun S _ => sum_eq_zero fun S' _ => ?_
    rw [ite_eq_right]
    exact fun hx => has hx.1

/-- A step from degree `T` to degree `T - T / 8`. -/
theorem exists_step (T : ℕ) :
    ∃ f : Finset α → Tab α → ZMod 2, IsStep T (T - T / 8) f := by
  have key : ∀ s : Finset α, ∃ φ : Tab α → ZMod 2, s.card ≤ T → ∀ (Y : Tab α)
      (a : Finset α), T - T / 8 < a.card →
        ∑ b ∈ a.powerset, φ (Y + shift b) = if a = s then 1 else 0 := by
    intro s
    by_cases hs : T - T / 8 < s.card ∧ s.card ≤ T
    · obtain ⟨hs1, hs2⟩ := hs
      obtain ⟨o, ho⟩ : s.Nonempty := card_pos.1 (by omega)
      obtain ⟨h, hh⟩ : ∃ h, h = s.card - (T - T / 8) := ⟨_, rfl⟩
      have h8 : 8 * h ≤ s.card := by omega
      have hcode : ∀ S' : Finset α, ∃ A : α → Fin h → α → ZMod 2,
          S' ⊆ s.erase o → S'.card < h → CodeProp (s \ insert o S') S' h A := by
        intro S'
        by_cases hS' : S' ⊆ s.erase o ∧ S'.card < h
        · obtain ⟨hS'E, hS'h⟩ := hS'
          have hoS' : o ∉ S' := fun hmem => (mem_erase.1 (hS'E hmem)).1 rfl
          have hc : insert o S' ⊆ s := insert_subset ho (hS'E.trans (erase_subset o s))
          obtain ⟨A, hA⟩ := exists_codeProp (s \ insert o S') S' h hS'h (by
            rw [card_sdiff_of_subset hc, card_insert_of_notMem hoS']
            omega)
          exact ⟨A, fun _ _ => hA⟩
        · exact ⟨fun _ _ _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hS'⟩
      choose A hA using hcode
      refine ⟨centreStep s o h (fun c => A (c.erase o)), ?_⟩
      intro _ Y a ha
      refine coeff_centreStep s o ho h h8 _ ?_ Y a (by omega)
      intro S' hS'E hS'h
      have hoS' : o ∉ S' := fun hmem => (mem_erase.1 (hS'E hmem)).1 rfl
      rw [erase_insert hoS']
      exact hA S' hS'E hS'h
    · refine ⟨fun _ => 0, fun hsT Y a ha => ?_⟩
      have hne : a ≠ s := by
        rintro rfl
        exact hs ⟨ha, hsT⟩
      simp [hne]
  choose f hf using key
  exact ⟨f, fun s hs Y a ha => hf s hs Y a ha⟩

end Retrieval
end CDS
