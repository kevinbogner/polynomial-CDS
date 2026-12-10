import FRouting.ApproximateRankCalculus

/-!
# Threshold gaps and sign rank

This file formalizes the deterministic final step of the paper: an entrywise
approximant that stays inside a two-sided threshold gap yields a matrix with
the desired Boolean sign pattern.  Subtracting the threshold costs at most
one in rank.
-/

namespace FRouting

universe uX uY

variable {X : Type uX} {Y : Type uY}

/-- A real matrix realizes a prescribed real sign matrix when every
entrywise product is strictly positive. -/
def RealizesSignPattern (S H : Matrix X Y ℝ) : Prop :=
  ∀ x y, 0 < S x y * H x y

/-- Minimum rank of a real matrix realizing `S`. -/
noncomputable def signRank [Fintype Y] (S : Matrix X Y ℝ) : ℕ :=
  sInf {r : ℕ | ∃ H : Matrix X Y ℝ, RealizesSignPattern S H ∧ H.rank = r}

/-- Any explicit realization gives an upper bound on sign rank. -/
theorem signRank_le_rank [Fintype Y] {S H : Matrix X Y ℝ}
    (hpattern : RealizesSignPattern S H) :
    signRank S ≤ H.rank := by
  apply Nat.sInf_le
  exact ⟨H, hpattern, rfl⟩

/-- Global negation preserves matrix rank. -/
theorem matrix_rank_neg [Fintype Y] (H : Matrix X Y ℝ) :
    (-H).rank = H.rank := by
  apply le_antisymm
  · simpa using matrix_rank_smul_le (-1 : ℝ) H
  · have h := matrix_rank_smul_le (-1 : ℝ) (-H)
    simpa using h

/-- Global negation of a sign matrix does not change sign rank. -/
theorem signRank_neg [Fintype Y] (S : Matrix X Y ℝ) :
    signRank (-S) = signRank S := by
  unfold signRank
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨H, hpattern, hrank⟩
    refine ⟨-H, ?_, ?_⟩
    · intro x y
      simpa [RealizesSignPattern] using hpattern x y
    · rw [matrix_rank_neg, hrank]
  · rintro ⟨H, hpattern, hrank⟩
    refine ⟨-H, ?_, ?_⟩
    · intro x y
      simpa [RealizesSignPattern] using hpattern x y
    · rw [matrix_rank_neg, hrank]

/-- The `{-1,+1}` sign matrix associated with a Boolean function. -/
def booleanSignMatrix (f : X → Y → Bool) : Matrix X Y ℝ :=
  fun x y => if f x y then 1 else -1

/-- Constant real matrix used to shift a threshold to zero. -/
def constantMatrix (θ : ℝ) : Matrix X Y ℝ := fun _ _ => θ

/-- The constant threshold matrix has rank at most one. -/
theorem rank_const_matrix_le_one [Fintype Y] (θ : ℝ) :
    Matrix.rank (constantMatrix (X := X) (Y := Y) θ) ≤ 1 := by
  let C : Matrix X Y ℝ := constantMatrix θ
  have hsep : ∀ x y, C x y =
      ∑ _k : Unit, (1 : ℝ) * θ := by simp [C, constantMatrix]
  have h := matrix_rank_le_card_of_separable C
    (fun _x (_k : Unit) => (1 : ℝ))
    (fun (_k : Unit) _y => θ) hsep
  simpa [C] using h

/-- Subtracting a constant threshold increases rank by at most one. -/
theorem rank_sub_const_le [Fintype Y] (K : Matrix X Y ℝ) (θ : ℝ) :
    Matrix.rank (K - constantMatrix (X := X) (Y := Y) θ) ≤ K.rank + 1 := by
  have hneg : Matrix.rank (-(constantMatrix (X := X) (Y := Y) θ)) ≤
      Matrix.rank (constantMatrix (X := X) (Y := Y) θ) := by
    simpa using matrix_rank_smul_le (-1 : ℝ)
      (constantMatrix (X := X) (Y := Y) θ)
  calc
    Matrix.rank (K - constantMatrix (X := X) (Y := Y) θ) =
        Matrix.rank (K + -(constantMatrix (X := X) (Y := Y) θ)) := by
          rw [sub_eq_add_neg]
    _ ≤ K.rank + Matrix.rank (-(constantMatrix (X := X) (Y := Y) θ)) :=
      matrix_rank_add_le _ _
    _ ≤ K.rank + 1 := Nat.add_le_add_left
      (hneg.trans (rank_const_matrix_le_one (X := X) (Y := Y) θ)) K.rank

/-- An entrywise approximant with error strictly smaller than the threshold
half-gap has the Boolean sign pattern after subtracting the threshold. -/
theorem realizesSignPattern_of_threshold_gap
    (f : X → Y → Bool) (χ K : Matrix X Y ℝ) (θ g η : ℝ)
    (hη : η < g)
    (hgap0 : ∀ x y, f x y = false → χ x y ≤ θ - g)
    (hgap1 : ∀ x y, f x y = true → θ + g ≤ χ x y)
    (hclose : EntrywiseClose η χ K) :
    RealizesSignPattern (booleanSignMatrix f)
      (K - constantMatrix (X := X) (Y := Y) θ) := by
  intro x y
  have habs := hclose x y
  have hlower : χ x y - η ≤ K x y := by
    rw [abs_le] at habs
    linarith [habs.1]
  have hupper : K x y ≤ χ x y + η := by
    rw [abs_le] at habs
    linarith [habs.2]
  cases hf : f x y with
  | false =>
      have hχ := hgap0 x y hf
      simp only [booleanSignMatrix, hf, Bool.false_eq_true, ↓reduceIte,
        Matrix.sub_apply, constantMatrix, neg_mul, one_mul]
      linarith
  | true =>
      have hχ := hgap1 x y hf
      simp only [booleanSignMatrix, hf, ↓reduceIte, Matrix.sub_apply,
        constantMatrix, one_mul]
      linarith

/-- Thresholding an explicit approximant gives the sign-rank upper bound
used before invoking the external Forster lower bound. -/
theorem signRank_boolean_le_rank_add_one [Fintype Y]
    (f : X → Y → Bool) (χ K : Matrix X Y ℝ) (θ g η : ℝ)
    (hη : η < g)
    (hgap0 : ∀ x y, f x y = false → χ x y ≤ θ - g)
    (hgap1 : ∀ x y, f x y = true → θ + g ≤ χ x y)
    (hclose : EntrywiseClose η χ K) :
    signRank (booleanSignMatrix f) ≤ K.rank + 1 := by
  exact (signRank_le_rank
    (realizesSignPattern_of_threshold_gap f χ K θ g η hη hgap0 hgap1 hclose)).trans
      (rank_sub_const_le K θ)

end FRouting
