import Mathlib
import FRouting.RankFactorization

/-!
# Entrywise approximate rank

This file gives the paper's real entrywise approximate rank and connects it
to the separable sampled-feature bounds from `RankFactorization`.
-/

namespace FRouting

open scoped BigOperators

universe uX uY uK uT

variable {X : Type uX} {Y : Type uY} {K : Type uK} {T : Type uT}

/-- Two real matrices are entrywise within `η`. -/
def EntrywiseClose (η : ℝ) (M Q : Matrix X Y ℝ) : Prop :=
  ∀ x y, |M x y - Q x y| ≤ η

/-- The minimum real rank of a matrix entrywise within `η` of `M`.
The definition is meaningful for every real `η`; applications use `η > 0`. -/
noncomputable def entrywiseApproxRank [Fintype Y] (η : ℝ) (M : Matrix X Y ℝ) : ℕ :=
  sInf {r : ℕ | ∃ Q : Matrix X Y ℝ, EntrywiseClose η M Q ∧ Q.rank = r}

/-- Any explicit entrywise approximant gives an upper bound on approximate
rank. -/
theorem entrywiseApproxRank_le_rank [Fintype Y] {η : ℝ} {M Q : Matrix X Y ℝ}
    (hclose : EntrywiseClose η M Q) :
    entrywiseApproxRank η M ≤ Q.rank := by
  apply Nat.sInf_le
  exact ⟨Q, hclose, rfl⟩

/-- For nonnegative error tolerance, the minimum in
`entrywiseApproxRank` is attained by an actual matrix. -/
theorem exists_entrywiseApproxRank_witness [Fintype Y] {η : ℝ}
    (hη : 0 ≤ η) (M : Matrix X Y ℝ) :
    ∃ Q : Matrix X Y ℝ,
      EntrywiseClose η M Q ∧ Q.rank = entrywiseApproxRank η M := by
  have hself : EntrywiseClose η M M := by
    intro x y
    simpa using hη
  have hnonempty : Set.Nonempty
      {r : ℕ | ∃ Q : Matrix X Y ℝ, EntrywiseClose η M Q ∧ Q.rank = r} :=
    ⟨M.rank, M, hself, rfl⟩
  rw [entrywiseApproxRank]
  exact Nat.sInf_mem hnonempty

/-- A sampled complex separable expansion whose real part approximates `M`
gives the exact rank bound used in the whole-path sampling step. -/
theorem entrywiseApproxRank_le_two_mul_cards_of_sum_complex_separable
    [Fintype Y] [Fintype K] [Fintype T]
    {η : ℝ} (M : Matrix X Y ℝ) (F : Matrix X Y ℂ)
    (left : T → X → K → ℂ) (right : T → K → Y → ℂ)
    (hF : ∀ x y, F x y = ∑ t : T, ∑ k : K, left t x k * right t k y)
    (hclose : EntrywiseClose η M
      ((fun x y => (F x y).re) : Matrix X Y ℝ)) :
    entrywiseApproxRank η M ≤ 2 * (Fintype.card T * Fintype.card K) := by
  exact (entrywiseApproxRank_le_rank hclose).trans
    (rank_re_le_two_mul_cards_of_sum_complex_separable F left right hF)

end FRouting
