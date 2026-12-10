module

public import CDS.Cube

@[expose] public section

/-! The code of the centre step exists, by counting. A code has one bit
`A q l p` for each row `q`, each of `h` layers `l` and each column `p`. For
vectors `v` on the layers and `m` on the columns, the value of the row `q` is
the sum of `v l * A q l p * m p`. The code is good if for all nonzero `v` and
`m` at least `h` rows have the value one and at least `h` rows have the value
zero. If there are fewer than `h` columns and at least `7 h` rows, a good code
exists: for fixed nonzero `v` and `m` the values of the rows of a uniform code
are uniform, and there are too few vectors with fewer than `h` ones or fewer
than `h` zeros to cover all codes. -/

namespace CDS
namespace Retrieval
open Finset

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] {h : ℕ}

/-- The value of the row `q` of the code `A` at the vectors `v` and `m`. -/
def rowValue (A : ι → Fin h → J → ZMod 2) (v : Fin h → ZMod 2) (m : J → ZMod 2) (q : ι) :
    ZMod 2 :=
  ∑ l, ∑ p, v l * A q l p * m p

/-- The values of all rows as an additive map of the code. -/
def rowHom (v : Fin h → ZMod 2) (m : J → ZMod 2) :
    (ι → Fin h → J → ZMod 2) →+ (ι → ZMod 2) where
  toFun A := rowValue A v m
  map_zero' := by
    funext q
    simp [rowValue]
  map_add' A B := by
    funext q
    simp [rowValue, mul_add, add_mul, sum_add_distrib]

omit [Fintype ι] [DecidableEq ι] [DecidableEq J] in
theorem rowHom_apply (v : Fin h → ZMod 2) (m : J → ZMod 2) (A : ι → Fin h → J → ZMod 2) :
    rowHom v m A = rowValue A v m := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- For nonzero `v` and `m` the rows take every vector of values. -/
theorem rowHom_surjective {v : Fin h → ZMod 2} {m : J → ZMod 2} (hv : v ≠ 0) (hm : m ≠ 0) :
    Function.Surjective (rowHom (ι := ι) v m) := by
  obtain ⟨l0, hl0⟩ := Function.ne_iff.1 hv
  obtain ⟨p0, hp0⟩ := Function.ne_iff.1 hm
  have hl1 : v l0 = 1 := (zmod2_cases (v l0)).resolve_left hl0
  have hp1 : m p0 = 1 := (zmod2_cases (m p0)).resolve_left hp0
  intro z
  refine ⟨fun q l p => if l = l0 ∧ p = p0 then z q else 0, ?_⟩
  funext q
  rw [rowHom_apply]
  unfold rowValue
  rw [sum_eq_single l0, sum_eq_single p0]
  · simp [hl1, hp1]
  · intro p _ hp
    simp [hp]
  · intro hmem
    exact absurd (mem_univ _) hmem
  · intro l _ hl
    simp [hl]
  · intro hmem
    exact absurd (mem_univ _) hmem

/-- The number of sets of rows with fewer than `h` elements. -/
def smallSets (ι : Type) [Fintype ι] (h : ℕ) : ℕ :=
  #(univ.filter fun t : Finset ι => #t < h)

omit [DecidableEq ι] in
/-- There are few sets with fewer than `h` elements. -/
theorem small_sets_bound (hN : h ≤ Fintype.card ι) :
    smallSets ι h * 4 ^ (Fintype.card ι - h + 1) ≤ 5 ^ Fintype.card ι := by
  have key := Fintype.sum_pow_mul_eq_add_pow ι (1 : ℕ) 4
  unfold smallSets
  calc #(univ.filter fun t : Finset ι => #t < h) * 4 ^ (Fintype.card ι - h + 1)
      = ∑ _t ∈ univ.filter fun t : Finset ι => #t < h, 4 ^ (Fintype.card ι - h + 1) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ t ∈ univ.filter fun t : Finset ι => #t < h,
          1 ^ #t * 4 ^ (Fintype.card ι - #t) := by
        refine sum_le_sum fun t ht => ?_
        rw [one_pow, one_mul]
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have := (mem_filter.1 ht).2
        omega
    _ ≤ ∑ t : Finset ι, 1 ^ #t * 4 ^ (Fintype.card ι - #t) :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ = 5 ^ Fintype.card ι := by rw [key]

theorem pow_bound {h N : ℕ} (hN : 7 * h ≤ N) : 16 ^ h * 5 ^ N ≤ 8 ^ N := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hN
  calc 16 ^ h * 5 ^ (7 * h + e) = (16 * 5 ^ 7) ^ h * 5 ^ e := by
        rw [pow_add, pow_mul, mul_pow]
        ring
    _ ≤ (8 ^ 7) ^ h * 8 ^ e :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) h) (Nat.pow_le_pow_left (by norm_num) e)
    _ = 8 ^ (7 * h + e) := by rw [pow_add, pow_mul]

/-- For fixed nonzero `v` and `m`, few codes have fewer than `h` rows with the
value `e`. -/
theorem bad_card {v : Fin h → ZMod 2} {m : J → ZMod 2} (hv : v ≠ 0) (hm : m ≠ 0)
    (e : ZMod 2) :
    #(univ.filter fun A : ι → Fin h → J → ZMod 2 =>
        #(univ.filter fun q => rowValue A v m q = e) < h) * 2 ^ Fintype.card ι ≤
      smallSets ι h * Fintype.card (ι → Fin h → J → ZMod 2) := by
  have hsurj := rowHom_surjective (ι := ι) hv hm
  have hfib : ∀ z : ι → ZMod 2,
      #(univ.filter fun A : ι → Fin h → J → ZMod 2 => rowHom v m A = z) =
        #(univ.filter fun A : ι → Fin h → J → ZMod 2 => rowHom v m A = 0) := fun z =>
    AddMonoidHom.card_fiber_eq_of_mem_range (rowHom v m) (hsurj z) (hsurj 0)
  generalize hF : #(univ.filter fun A : ι → Fin h → J → ZMod 2 => rowHom v m A = 0) = F
    at hfib
  have htot : Fintype.card (ι → Fin h → J → ZMod 2) = 2 ^ Fintype.card ι * F := by
    calc Fintype.card (ι → Fin h → J → ZMod 2)
        = #(univ : Finset (ι → Fin h → J → ZMod 2)) := card_univ.symm
      _ = ∑ z : ι → ZMod 2,
            #(univ.filter fun A : ι → Fin h → J → ZMod 2 => rowHom v m A = z) :=
          card_eq_sum_card_fiberwise (fun _ _ => mem_coe.2 (mem_univ _))
      _ = ∑ _z : ι → ZMod 2, F := sum_congr rfl fun z _ => hfib z
      _ = 2 ^ Fintype.card ι * F := by
          rw [sum_const, card_univ, smul_eq_mul, Fintype.card_fun, ZMod.card]
  have hbad : #(univ.filter fun A : ι → Fin h → J → ZMod 2 =>
        #(univ.filter fun q => rowValue A v m q = e) < h) ≤
      #(univ.filter fun z : ι → ZMod 2 => #(univ.filter fun q => z q = e) < h) * F := by
    calc #(univ.filter fun A : ι → Fin h → J → ZMod 2 =>
          #(univ.filter fun q => rowValue A v m q = e) < h)
        = ∑ z ∈ univ.filter fun z : ι → ZMod 2 => #(univ.filter fun q => z q = e) < h,
            #((univ.filter fun A : ι → Fin h → J → ZMod 2 =>
              #(univ.filter fun q => rowValue A v m q = e) < h).filter
                fun A => rowHom v m A = z) :=
          card_eq_sum_card_fiberwise (fun A hA =>
            mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hA)).2⟩))
      _ ≤ ∑ _z ∈ univ.filter fun z : ι → ZMod 2 => #(univ.filter fun q => z q = e) < h, F := by
          refine sum_le_sum fun z _ => ?_
          rw [← hfib z]
          exact card_le_card (filter_subset_filter _ (subset_univ _))
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hZ : #(univ.filter fun z : ι → ZMod 2 => #(univ.filter fun q => z q = e) < h) ≤
      smallSets ι h := by
    unfold smallSets
    refine card_le_card_of_injOn (fun z => univ.filter fun q => z q = e) ?_ ?_
    · intro z hz
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hz)).2⟩)
    · intro z _ z' _ hzz
      have hzz' : (univ.filter fun q => z q = e) = univ.filter fun q => z' q = e := hzz
      funext q
      have hq := Finset.ext_iff.1 hzz' q
      simp only [mem_filter, mem_univ, true_and] at hq
      exact zmod2_eq_of_iff _ _ _ hq
  calc _ ≤ #(univ.filter fun z : ι → ZMod 2 => #(univ.filter fun q => z q = e) < h) * F *
          2 ^ Fintype.card ι := Nat.mul_le_mul_right _ hbad
    _ ≤ smallSets ι h * F * 2 ^ Fintype.card ι :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hZ)
    _ = smallSets ι h * Fintype.card (ι → Fin h → J → ZMod 2) := by
        rw [htot]
        ring

/-- A good code exists if there are fewer than `h` columns and at least `7 h`
rows. -/
theorem exists_code (hJ : Fintype.card J < h) (hι : 7 * h ≤ Fintype.card ι) :
    ∃ A : ι → Fin h → J → ZMod 2, ∀ v : Fin h → ZMod 2, v ≠ 0 → ∀ m : J → ZMod 2, m ≠ 0 →
      ∀ e : ZMod 2, h ≤ #(univ.filter fun q => rowValue A v m q = e) := by
  by_contra hcon
  push Not at hcon
  have hh : 1 ≤ h := by omega
  have hCpos : 0 < Fintype.card (ι → Fin h → J → ZMod 2) := Fintype.card_pos
  generalize hC : Fintype.card (ι → Fin h → J → ZMod 2) = C at hCpos
  have hK := small_sets_bound (ι := ι) (h := h) (by omega)
  have hKpos : 0 < smallSets ι h :=
    card_pos.2 ⟨∅, mem_filter.2 ⟨mem_univ _, by rw [card_empty]; omega⟩⟩
  have hpow := pow_bound hι
  let P : Finset ((Fin h → ZMod 2) × (J → ZMod 2) × ZMod 2) :=
    univ.filter fun x => x.1 ≠ 0 ∧ x.2.1 ≠ 0
  let bad : (Fin h → ZMod 2) × (J → ZMod 2) × ZMod 2 → Finset (ι → Fin h → J → ZMod 2) :=
    fun x => univ.filter fun A => #(univ.filter fun q => rowValue A x.1 x.2.1 q = x.2.2) < h
  have hcover : (univ : Finset (ι → Fin h → J → ZMod 2)) ⊆ P.biUnion bad := by
    intro A _
    obtain ⟨v, hv, m, hm, e, he⟩ := hcon A
    exact mem_biUnion.2 ⟨(v, m, e), mem_filter.2 ⟨mem_univ _, hv, hm⟩,
      mem_filter.2 ⟨mem_univ _, he⟩⟩
  have h1 : C ≤ ∑ x ∈ P, #(bad x) := by
    calc C = #(univ : Finset (ι → Fin h → J → ZMod 2)) := by rw [card_univ, hC]
      _ ≤ #(P.biUnion bad) := card_le_card hcover
      _ ≤ ∑ x ∈ P, #(bad x) := card_biUnion_le
  have h2 : ∀ x ∈ P, #(bad x) * 2 ^ Fintype.card ι ≤ smallSets ι h * C := fun x hx => by
    rw [← hC]
    exact bad_card (mem_filter.1 hx).2.1 (mem_filter.1 hx).2.2 x.2.2
  have h3 : #P ≤ 2 ^ h * (2 ^ Fintype.card J * 2) := by
    calc #P ≤ Fintype.card ((Fin h → ZMod 2) × (J → ZMod 2) × ZMod 2) := card_le_univ P
      _ = 2 ^ h * (2 ^ Fintype.card J * 2) := by
          rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
            ZMod.card, Fintype.card_fin]
  have h4 : C * 2 ^ Fintype.card ι ≤
      2 ^ h * (2 ^ Fintype.card J * 2) * (smallSets ι h * C) := by
    calc C * 2 ^ Fintype.card ι ≤ (∑ x ∈ P, #(bad x)) * 2 ^ Fintype.card ι :=
          Nat.mul_le_mul_right _ h1
      _ = ∑ x ∈ P, #(bad x) * 2 ^ Fintype.card ι := sum_mul _ _ _
      _ ≤ ∑ _x ∈ P, smallSets ι h * C := sum_le_sum h2
      _ = #P * (smallSets ι h * C) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ h3
  generalize smallSets ι h = K at hK hKpos h4
  generalize Fintype.card ι = N at hι hK hpow h4
  generalize Fintype.card J = j at hJ h4
  have ha : 2 ^ N ≤ 4 ^ h * K := by
    have hle : C * 2 ^ N ≤ C * (4 ^ h * K) := by
      calc C * 2 ^ N ≤ 2 ^ h * (2 ^ j * 2) * (K * C) := h4
        _ ≤ 2 ^ h * 2 ^ h * (K * C) := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
            calc 2 ^ j * 2 = 2 ^ (j + 1) := (pow_succ 2 j).symm
              _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hJ
        _ = C * (4 ^ h * K) := by
            rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
            ring
    exact Nat.le_of_mul_le_mul_left hle hCpos
  have hb : 4 * (4 ^ h * K) ≤ 2 ^ N := by
    have h44 : 4 ^ (N - h + 1) * 4 ^ h = 4 * 4 ^ N := by
      rw [← pow_add, show N - h + 1 + h = N + 1 by omega, pow_succ]
      ring
    have hle : 4 * (4 ^ h * K) * 4 ^ N ≤ 2 ^ N * 4 ^ N := by
      calc 4 * (4 ^ h * K) * 4 ^ N = 4 ^ h * K * (4 * 4 ^ N) := by ring
        _ = 4 ^ h * K * (4 ^ (N - h + 1) * 4 ^ h) := by rw [h44]
        _ = 16 ^ h * (K * 4 ^ (N - h + 1)) := by
            rw [show (16 : ℕ) = 4 * 4 by norm_num, mul_pow]
            ring
        _ ≤ 16 ^ h * 5 ^ N := Nat.mul_le_mul_left _ hK
        _ ≤ 8 ^ N := hpow
        _ = 2 ^ N * 4 ^ N := by rw [show (8 : ℕ) = 2 * 4 by norm_num, mul_pow]
    exact Nat.le_of_mul_le_mul_right hle (by positivity)
  have hpos : 0 < 4 ^ h * K := Nat.mul_pos (by positivity) hKpos
  generalize 4 ^ h * K = X at ha hb hpos
  generalize 2 ^ N = Z at ha hb
  omega

end Retrieval
end CDS
