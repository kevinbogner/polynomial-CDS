module

public import CDS.Tails
public import CDS.ChiSquare

@[expose] public section

/-! Blocks of slots. A block has `M` slots with independent tapes, and its
tape also names one slot. For the secret `0` every slot is a background. For
the secret `1` the named slot is a pulse and the others are backgrounds.
There are `T` independent blocks. If the law of a pulse is the law of a
background times a bounded ratio, the two laws of all blocks are close. -/
noncomputable section

namespace CDS.Blocks
open scoped BigOperators Classical
open Finset

variable {Ω O : Type} {T M : ℕ}

/-- The tape of all blocks. -/
abbrev Tape (T M : ℕ) (Ω : Type) := Fin T → Fin M × (Fin M → Ω)

/-- Every slot is a background. -/
def view0 (B : Ω → O) (t : Tape T M Ω) : Fin T → Fin M → O := fun b j => B ((t b).2 j)

/-- The named slot of each block is a pulse. -/
def view1 (P B : Ω → O) (t : Tape T M Ω) : Fin T → Fin M → O :=
  fun b j => if j = (t b).1 then P ((t b).2 j) else B ((t b).2 j)

/-- No named slot has the property `C` with probability `(1 - prob C) ^ T`. -/
theorem prob_all_miss [Fintype Ω] [Nonempty Ω] [NeZero M] (C : Ω → Prop) :
    prob (fun t : Tape T M Ω => ∀ b, ¬ C ((t b).2 (t b).1)) = (1 - prob C) ^ T := by
  rw [prob_forall (fun (_ : Fin T) (τ : Fin M × (Fin M → Ω)) => ¬ C (τ.2 τ.1)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prob_pick (fun ω => ¬ C ω), prob_not]

theorem mass_view0 [Fintype Ω] [NeZero M] (B : Ω → O) (Z : Fin T → Fin M → O) :
    mass (view0 (T := T) (M := M) B) Z = ∏ b, ∏ j, mass B (Z b j) := by
  have h1 := mass_pi (fun (_ : Fin T) (τ : Fin M × (Fin M → Ω)) => fun j => B (τ.2 j)) Z
  refine h1.trans (Finset.prod_congr rfl fun b _ => ?_)
  refine (mass_fst (fun (_ : Fin M) (ω : Fin M → Ω) => fun j => B (ω j)) (Z b)).trans ?_
  rw [Fintype.expect_const]
  exact mass_pi (fun (_ : Fin M) (ω₀ : Ω) => B ω₀) (Z b)

theorem mass_ite (c : Prop) [Decidable c] (P B : Ω → O) (o : O) :
    mass (fun ω => if c then P ω else B ω) o = if c then mass P o else mass B o := by
  split_ifs <;> rfl

theorem mass_view1 [Fintype Ω] (P B : Ω → O) (Z : Fin T → Fin M → O) :
    mass (view1 (T := T) (M := M) P B) Z =
      ∏ b, 𝔼 i, ∏ j, (if j = i then mass P (Z b j) else mass B (Z b j)) := by
  have h1 := mass_pi (fun (_ : Fin T) (τ : Fin M × (Fin M → Ω)) =>
    fun j => if j = τ.1 then P (τ.2 j) else B (τ.2 j)) Z
  refine h1.trans (Finset.prod_congr rfl fun b _ => ?_)
  refine (mass_fst (fun (i : Fin M) (ω : Fin M → Ω) =>
    fun j => if j = i then P (ω j) else B (ω j)) (Z b)).trans ?_
  apply Finset.expect_congr rfl
  intro i _
  refine (mass_pi (fun (j : Fin M) (ω₀ : Ω) => if j = i then P ω₀ else B ω₀) (Z b)).trans ?_
  apply Finset.prod_congr rfl
  intro j _
  exact mass_ite _ _ _ _

/-- The law of a block with a pulse is the law of a block of backgrounds
times the average of the ratio over the slots. -/
theorem block_ratio (P B : Ω → O) (L : O → ℝ) (hL : ∀ o, mass P o = L o * mass B o)
    (z : Fin M → O) :
    𝔼 i, ∏ j, (if j = i then mass P (z j) else mass B (z j)) =
      (𝔼 i, L (z i)) * ∏ j, mass B (z j) := by
  rw [Finset.expect_mul]
  apply Finset.expect_congr rfl
  intro i _
  have hfac : ∀ j, (if j = i then mass P (z j) else mass B (z j)) =
      (if j = i then L (z j) else 1) * mass B (z j) := by
    intro j
    by_cases h : j = i
    · rw [ite_eq_left h, ite_eq_left h]
      exact hL _
    · rw [ite_eq_right h, ite_eq_right h, one_mul]
  simp only [hfac, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

theorem inner_sum [Fintype O] (b L : O → ℝ) (hb : ∑ o, b o = 1) (hbL : ∑ o, b o * L o = 1)
    (i i' : Fin M) :
    ∑ z : Fin M → O, (∏ j, b (z j)) * L (z i) * L (z i') =
      if i = i' then ∑ o, b o * L o ^ 2 else 1 := by
  have hprod : ∀ z : Fin M → O, (∏ j, b (z j)) * L (z i) * L (z i') =
      ∏ j, (b (z j) * (if j = i then L (z j) else 1) * (if j = i' then L (z j) else 1)) := by
    intro z
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp only [hprod]
  rw [← Fintype.prod_sum (fun (j : Fin M) (o : O) =>
    b o * (if j = i then L o else 1) * (if j = i' then L o else 1))]
  by_cases hii : i = i'
  · subst hii
    rw [ite_eq_left rfl, Fintype.prod_eq_single i]
    · apply Finset.sum_congr rfl
      intro o _
      rw [ite_eq_left rfl]
      ring
    · intro j hj
      simp only [hj, ite_false, mul_one]
      exact hb
  · rw [ite_eq_right hii]
    apply Finset.prod_eq_one
    intro j _
    by_cases h1 : j = i
    · subst h1
      simp only [ite_true, hii, ite_false, mul_one]
      exact hbL
    · by_cases h2 : j = i'
      · subst h2
        simp only [h1, ite_false, ite_true, mul_one]
        exact hbL
      · simp only [h1, h2, ite_false, mul_one]
        exact hb

/-- The second moment of the averaged ratio under a block of backgrounds. -/
theorem block_second [Fintype O] [NeZero M] (b L : O → ℝ) (hb : ∑ o, b o = 1) (hbL : ∑ o, b o * L o = 1) :
    ∑ z : Fin M → O, (∏ j, b (z j)) * (𝔼 i, L (z i)) ^ 2 =
      1 + (∑ o, b o * L o ^ 2 - 1) / M := by
  have hsq : ∀ z : Fin M → O, (𝔼 i, L (z i)) ^ 2 = 𝔼 i, 𝔼 i', L (z i) * L (z i') := by
    intro z
    rw [sq, Fintype.expect_mul_expect]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∑ o, b o * L o ^ 2 := ⟨_, rfl⟩
  rw [← hE]
  have hin : ∀ i : Fin M, 𝔼 i' : Fin M, (if i = i' then E else 1) = 1 + (E - 1) / M := by
    intro i
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    have h1 : ∀ i' : Fin M, (if i = i' then E else (1 : ℝ)) =
        (if i = i' then E - 1 else 0) + 1 := by
      intro i'
      split_ifs <;> ring
    have hsum : ∑ i' : Fin M, (if i = i' then E else (1 : ℝ)) = (E - 1) + M := by
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum]
    have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    field_simp
    ring
  calc ∑ z : Fin M → O, (∏ j, b (z j)) * (𝔼 i, L (z i)) ^ 2
      = ∑ z : Fin M → O, 𝔼 i, 𝔼 i', (∏ j, b (z j)) * L (z i) * L (z i') := by
        apply Finset.sum_congr rfl
        intro z _
        rw [hsq, Finset.mul_expect]
        apply Finset.expect_congr rfl
        intro i _
        rw [Finset.mul_expect]
        apply Finset.expect_congr rfl
        intro i' _
        ring
    _ = 𝔼 i, 𝔼 i', ∑ z : Fin M → O, (∏ j, b (z j)) * L (z i) * L (z i') := by
        rw [← Finset.expect_sum_comm]
        apply Finset.expect_congr rfl
        intro i _
        rw [← Finset.expect_sum_comm]
    _ = 𝔼 i : Fin M, 𝔼 i' : Fin M, (if i = i' then E else 1) := by
        apply Finset.expect_congr rfl
        intro i _
        apply Finset.expect_congr rfl
        intro i' _
        rw [hE]
        exact inner_sum b L hb hbL i i'
    _ = 1 + (E - 1) / M := by
        simp only [hin]
        exact Fintype.expect_const _

/-- The two laws of all blocks. If the law of a pulse is the law of a
background times a ratio of at most `c`, the square of the `ℓ¹`
distance of the laws is at most `(1 + (c - 1) / M) ^ T - 1`. -/
theorem blocks_bound [Fintype Ω] [Nonempty Ω] [Fintype O] [NeZero M] (P B : Ω → O)
    (L : O → ℝ) (c : ℝ) (hLc : ∀ o, L o ≤ c)
    (hL : ∀ o, mass P o = L o * mass B o) :
    (∑ Z, |mass (view0 (T := T) (M := M) B) Z - mass (view1 P B) Z|) ^ 2 ≤
      (1 + (c - 1) / M) ^ T - 1 := by
  have hbL : ∑ o, mass B o * L o = 1 := by
    rw [← sum_mass P]
    exact Finset.sum_congr rfl fun o _ => by rw [hL o, mul_comm]
  have hE2 : ∑ o, mass B o * L o ^ 2 ≤ c := by
    calc ∑ o, mass B o * L o ^ 2 = ∑ o, mass P o * L o :=
          Finset.sum_congr rfl fun o _ => by
            rw [hL o]
            ring
      _ ≤ ∑ o, mass P o * c :=
          Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hLc o) (mass_nonneg _ _)
      _ = c := by rw [← Finset.sum_mul, sum_mass P, one_mul]
  have h1 : ∀ Z : Fin T → Fin M → O, mass (view1 P B) Z =
      (∏ b, 𝔼 i, L (Z b i)) * mass (view0 B) Z := by
    intro Z
    rw [mass_view1, mass_view0]
    simp only [block_ratio P B L hL, Finset.prod_mul_distrib]
  have hchi := chi_square (mass (view0 (T := T) (M := M) B)) (mass (view1 P B))
    (fun Z => ∏ b, 𝔼 i, L (Z b i)) (fun Z => mass_nonneg _ _) (sum_mass _) (sum_mass _) h1
  refine hchi.trans ?_
  rw [sub_le_sub_iff_right]
  have hterm : ∀ Z : Fin T → Fin M → O,
      mass (view0 B) Z * (∏ b, 𝔼 i, L (Z b i)) ^ 2 =
        ∏ b, ((∏ j, mass B (Z b j)) * (𝔼 i, L (Z b i)) ^ 2) := by
    intro Z
    rw [mass_view0, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin T) (z : Fin M → O) =>
    (∏ j, mass B (z j)) * (𝔼 i, L (z i)) ^ 2), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hnn : 0 ≤ ∑ z : Fin M → O, (∏ j, mass B (z j)) * (𝔼 i, L (z i)) ^ 2 :=
    Finset.sum_nonneg fun z _ =>
      mul_nonneg (Finset.prod_nonneg fun j _ => mass_nonneg _ _) (sq_nonneg _)
  refine pow_le_pow_left₀ hnn ?_ T
  rw [block_second (mass B) L (sum_mass B) hbL]
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hdiv := div_le_div_of_nonneg_right (sub_le_sub_right hE2 1) hM.le
  linarith

end CDS.Blocks
