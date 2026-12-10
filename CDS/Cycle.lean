module

public import CDS.Fibers
public import CDS.Interfaces

@[expose] public section

/-! Labelings of a cycle. The sites `0, …, m - 1` form a cycle, and each site
`K` holds one bit `a K`. A labeling `w` gives one bit to each site. The edge
from `K` to `K + 1` passes if `w (K + 1) = w K + a K`, and the labeling
closes if every edge passes. A closing labeling exists if and only if the
bits `a K` add up to zero. -/
noncomputable section

namespace CDS.Cycle
open scoped BigOperators Classical
open Finset

variable {m : ℕ} [NeZero m]

/-- Every edge passes. -/
def Closes (a w : Fin m → Bit) : Prop := ∀ i, w (i + 1) = w i + a i

/-- The labeling `v` with the label of the site `K + 1` replaced, so that
the edge from `K` carries the bit `c`. -/
def label (K : Fin m) (c : Bit) (v : Fin m → Bit) : Fin m → Bit :=
  Function.update v (K + 1) (v K + c)

/-- The number of edges `K` with `w (K + 1) = w K + a K + e`. For `e = 0`
these are the edges that pass, for `e = 1` the edges that fail. -/
def passes (e : Bit) (a w : Fin m → Bit) : ℕ :=
  (univ.filter fun K => w (K + 1) = w K + (a K + e)).card

theorem val_succ (i : Fin m) : (i + 1).val = (i.val + 1) % m := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]

theorem succ_ne (hm : 2 ≤ m) (K : Fin m) : K + 1 ≠ K := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_succ] at hv
  have hK := K.2
  by_cases hlt : K.val + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have hKm : K.val + 1 = m := by omega
    rw [hKm, Nat.mod_self] at hv
    omega

/-- The bits of a cycle with a closing labeling add up to zero. -/
theorem closes_sum {a w : Fin m → Bit} (h : Closes a w) : ∑ i, a i = 0 := by
  have ha : ∀ i, a i = w (i + 1) + w i := by
    intro i
    rw [h i, add_comm (w i), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  calc ∑ i, a i = ∑ i, (w (i + 1) + w i) := Finset.sum_congr rfl fun i _ => ha i
    _ = ∑ i, w (i + 1) + ∑ i, w i := Finset.sum_add_distrib
    _ = ∑ i, w i + ∑ i, w i :=
        congrArg (fun t => t + ∑ i, w i) (Equiv.sum_comp (Equiv.addRight (1 : Fin m)) w)
    _ = 0 := CharTwo.add_self_eq_zero _

/-- If the bits add up to zero, the partial sums are a closing labeling. -/
theorem exists_closes {a : Fin m → Bit} (h : ∑ i, a i = 0) : ∃ w, Closes a w := by
  refine ⟨fun i => ∑ j : Fin m, if j.val < i.val then a j else 0, fun i => ?_⟩
  by_cases hi : i.val + 1 < m
  · have hv : (i + 1).val = i.val + 1 := by rw [val_succ, Nat.mod_eq_of_lt hi]
    have hsplit : ∀ j : Fin m, (if j.val < (i + 1).val then a j else 0) =
        (if j.val < i.val then a j else 0) + (if j = i then a j else 0) := by
      intro j
      rw [hv]
      by_cases h1 : j.val < i.val
      · have hne : j ≠ i := fun h' => by
          rw [h'] at h1
          exact lt_irrefl _ h1
        have h2 : j.val < i.val + 1 := by omega
        simp [h1, hne, h2]
      · by_cases h2 : j = i
        · subst h2
          simp
        · have h3 : ¬ j.val < i.val + 1 := fun h3 => h2 (Fin.ext (by omega))
          simp [h1, h2, h3]
    change (∑ j : Fin m, if j.val < (i + 1).val then a j else 0) =
      (∑ j : Fin m, if j.val < i.val then a j else 0) + a i
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · have hv : (i + 1).val = 0 := by
      rw [val_succ]
      have hi2 := i.2
      have him : i.val + 1 = m := by omega
      rw [him, Nat.mod_self]
    have hlast : ∀ j : Fin m, (if j.val < i.val then a j else 0) =
        a j - (if j = i then a j else 0) := by
      intro j
      by_cases h2 : j = i
      · subst h2
        simp
      · have hj2 := j.2
        have hne : j.val ≠ i.val := fun h' => h2 (Fin.ext h')
        have h3 : j.val < i.val := by omega
        simp [h2, h3]
    change (∑ j : Fin m, if j.val < (i + 1).val then a j else 0) =
      (∑ j : Fin m, if j.val < i.val then a j else 0) + a i
    simp only [hv, Nat.not_lt_zero, ite_false, Finset.sum_const_zero, hlast,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h]
    ring

theorem label_succ (K : Fin m) (c : Bit) (v : Fin m → Bit) :
    label K c v (K + 1) = v K + c := by
  unfold label
  exact Function.update_self _ _ _

theorem label_of_ne (K : Fin m) (c : Bit) (v : Fin m → Bit) {i : Fin m} (h : i ≠ K + 1) :
    label K c v i = v i := by
  unfold label
  exact Function.update_of_ne h _ _

theorem label_self (hm : 2 ≤ m) (K : Fin m) (c : Bit) (v : Fin m → Bit) :
    label K c v K = v K :=
  label_of_ne K c v (succ_ne hm K).symm

/-- A closing labeling already carries the bit `a K` on the edge from `K`. -/
theorem label_eq_self {a w : Fin m → Bit} (h : Closes a w) (K : Fin m) :
    label K (a K) w = w := by
  unfold label
  rw [← h K]
  exact Function.update_eq_self _ _

/-- A labeling whose edge from `K` carries `a K + 1` does not close. -/
theorem not_closes_label (hm : 2 ≤ m) (a : Fin m → Bit) (K : Fin m) (v : Fin m → Bit) :
    ¬ Closes a (label K (a K + 1) v) := by
  intro h
  have hK := h K
  rw [label_succ, label_self hm] at hK
  have h1 : a K + 1 = a K := add_left_cancel hK
  have key : ∀ t : Bit, t + 1 ≠ t := by decide
  exact key _ h1

/-- The fair bits index precisely the vertices other than the successor of the hidden edge. -/
def freeSites (K : Fin m) : Fin (m - 1) ≃ {i : Fin m // i ≠ K + 1} :=
  Fintype.equivOfCardEq (by simp)

def freeLabels (K : Fin m) (v : Fin (m - 1) → Bit) (i : Fin m) : Bit :=
  if hi : i ≠ K + 1 then v ((freeSites K).symm ⟨i, hi⟩) else 0

def sample (K : Fin m) (c : Bit) (v : Fin (m - 1) → Bit) : Fin m → Bit :=
  label K c (freeLabels K v)

/-- Filling the forced vertex gives a bijection onto all labelings obeying this edge. -/
def sampleEquiv (hm : 2 ≤ m) (K : Fin m) (c : Bit) :
    (Fin (m - 1) → Bit) ≃ {w : Fin m → Bit // w (K + 1) = w K + c} where
  toFun v := ⟨sample K c v, by simp only [sample, label_succ, label_self hm]⟩
  invFun w j := w.1 (freeSites K j).1
  left_inv v := by
    funext j
    simp [sample, label_of_ne K c _ (freeSites K j).2, freeLabels, (freeSites K j).2]
  right_inv w := by
    apply Subtype.ext
    funext i
    change sample K c (fun j => w.val (freeSites K j).val) i = w.val i
    by_cases hi : i = K + 1
    · subst i
      rw [sample, label_succ, w.property]
      simp [freeLabels, (succ_ne hm K).symm]
    · simp [sample, label_of_ne K c _ hi, freeLabels, hi]

theorem sample_count (hm : 2 ≤ m) (K : Fin m) (c : Bit) (w : Fin m → Bit) :
    count (sample K c) w = if w (K + 1) = w K + c then 1 else 0 := by
  let e := sampleEquiv hm K c
  split_ifs with h
  · have eqv : {v // sample K c v = w} ≃ Unit := {
      toFun := fun _ => ()
      invFun := fun _ => ⟨e.symm ⟨w, h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨w,h⟩)⟩
      left_inv := fun v => Subtype.ext (e.injective (by
        rw [e.apply_symm_apply]
        exact Subtype.ext v.2.symm))
      right_inv := fun _ => rfl }
    simpa [count] using Nat.card_congr eqv
  · have : IsEmpty {v // sample K c v = w} := ⟨fun ⟨v,hv⟩ =>
      h (hv ▸ (e v).property)⟩
    exact Nat.card_of_isEmpty

theorem sum_sample_count (hm : 2 ≤ m) (e : Bit) (a w : Fin m → Bit) :
    ∑ K, count (sample K (a K + e)) w = passes e a w := by
  simp only [sample_count hm, passes, Finset.card_filter]

/-- When the edge answers have even parity, either first bit determines one closing labeling. -/
def closingEquiv {a : Fin m → Bit} (hsum : ∑ i, a i = 0) :
    {w : Fin m → Bit // Closes a w} ≃ Bit := by
  let base := Classical.choose (exists_closes hsum)
  have hb : Closes a base := Classical.choose_spec (exists_closes hsum)
  refine {
    toFun := fun w => w.1 0 - base 0
    invFun := fun b => ⟨fun i => base i + b, fun i => by change base (i+1) + b = base i + b + a i; rw [hb i]; ring⟩
    right_inv := fun b => by change base 0 + b - base 0 = b; abel
    left_inv := ?_ }
  intro w
  apply Subtype.ext
  funext i
  have step (j : ℕ) (hj : j < m) : base ⟨j,hj⟩ + (w.1 0 - base 0) = w.1 ⟨j,hj⟩ := by
    induction j with
    | zero => change base 0 + (w.val 0 - base 0) = w.val 0; abel
    | succ j ih =>
      have hj' : j < m := by omega
      let k : Fin m := ⟨j,hj'⟩
      have hk : (⟨j+1,hj⟩ : Fin m) = k+1 := Fin.ext (by
        change j+1 = (k+1).val
        rw [val_succ, Nat.mod_eq_of_lt hj])
      rw [hk, hb k, w.property k, add_right_comm, ih hj']
  exact step i.val i.isLt

/-- Every edge passes or fails. -/
theorem passes_add (a w : Fin m → Bit) : passes 0 a w + passes 1 a w = m := by
  unfold passes
  have key : ∀ u t : Bit, u = t + 1 ↔ ¬ u = t := by decide
  have hfil : (univ.filter fun K : Fin m => w (K + 1) = w K + (a K + 1)) =
      univ.filter fun K => ¬ w (K + 1) = w K + (a K + 0) := by
    apply Finset.filter_congr
    intro K _
    rw [add_zero, ← add_assoc]
    exact key _ _
  rw [hfil]
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
    (fun K => w (K + 1) = w K + (a K + 0))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- A labeling that does not close has an edge that fails. -/
theorem passes_pos {a w : Fin m → Bit} (h : ¬ Closes a w) : 1 ≤ passes 1 a w := by
  unfold Closes at h
  push Not at h
  obtain ⟨K, hK⟩ := h
  unfold passes
  apply Finset.card_pos.mpr
  refine ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ K, ?_⟩⟩
  have key : ∀ u t : Bit, u ≠ t → u = t + 1 := by decide
  rw [← add_assoc]
  exact key _ _ hK

end CDS.Cycle
