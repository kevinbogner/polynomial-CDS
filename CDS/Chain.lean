module

public import CDS.Scheme
public import CDS.Singles
public import CDS.Centre

@[expose] public section

/-! The chain of steps. From degree `T ≥ 8` the centre step leads to degree
`T - T / 8`, and from degree `1 ≤ T ≤ 7` the diagonal step leads to degree
`T - 1`. Each step costs one server, so the number of servers grows like the
logarithm of `T`. -/

namespace CDS
namespace Retrieval

/-- The number of retrieval steps obeys the base-8/7 logarithmic estimate and
the integer bound used for the polynomial resource count. -/
theorem Sch.exists_bounds (α : Type) [DecidableEq α] [Fintype α] (T : ℕ) :
    ∃ R, Sch α T R ∧ R ≤ T ∧ (1 ≤ T → 1 ≤ R) ∧
      (8 / 7 : ℝ) ^ R ≤ (8 / 7 : ℝ) ^ 6 * (max 2 (T - 7) : ℕ) ∧
      (R + 64) ^ 2 * 16 ^ R ≤ 2 ^ 28 * (max 2 (T - 7)) ^ 21 := by
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    rcases Nat.eq_zero_or_pos T with rfl | hpos
    · exact ⟨0, Sch.zero, le_rfl, by omega, by norm_num, by norm_num⟩
    obtain ⟨T', hlt, hT', f, hf⟩ : ∃ T', T' < T ∧ (8 ≤ T → T' = T - T / 8) ∧
        ∃ f : Finset α → Tab α → ZMod 2, IsStep T T' f := by
      by_cases h8 : T < 8
      · exact ⟨T - 1, by omega, by omega, singles T, singles_step hpos⟩
      · obtain ⟨f, hf⟩ := exists_step (α := α) T
        exact ⟨T - T / 8, by omega, fun _ => rfl, f, hf⟩
    obtain ⟨R, hR, hRT, _, hlog, hpow⟩ := ih T' hlt
    refine ⟨R + 1, Sch.succ hf hR, by omega, fun _ => by omega, ?_, ?_⟩
    · by_cases h9 : T ≤ 9
      · calc (8 / 7 : ℝ) ^ (R + 1) ≤ (8 / 7 : ℝ) ^ 9 :=
              pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ (8 / 7 : ℝ) ^ 6 * 2 := by norm_num
          _ ≤ _ := by gcongr; exact_mod_cast le_max_left 2 (T - 7)
      have heq := hT' (by omega)
      subst heq
      have hshrink : 8 * (T - T / 8 - 7) ≤ 7 * (T - 7) := by omega
      have hx : (8 : ℝ) * (T - T / 8 - 7 : ℕ) ≤ 7 * (T - 7 : ℕ) := by exact_mod_cast hshrink
      rw [max_eq_right (by omega : 2 ≤ T - T / 8 - 7)] at hlog
      rw [max_eq_right (by omega : 2 ≤ T - 7), pow_succ]
      nlinarith
    by_cases h9 : T ≤ 9
    · calc (R + 1 + 64) ^ 2 * 16 ^ (R + 1)
          ≤ 73 ^ 2 * 16 ^ 9 := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
              (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ ≤ 2 ^ 28 * 2 ^ 21 := by norm_num
        _ ≤ 2 ^ 28 * (max 2 (T - 7)) ^ 21 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left _ _) _)
    have hT'eq := hT' (by omega)
    subst hT'eq
    have h1 : 2 ≤ T - T / 8 - 7 := by omega
    rw [max_eq_right h1] at hpow
    rw [max_eq_right (by omega : 2 ≤ T - 7)]
    -- The ratio of consecutive weights is at most 16 · (65/64)².
    have hweight : 64 * (R + 1 + 64) ≤ 65 * (R + 64) := by omega
    have hshrink : 8 * (T - T / 8 - 7) ≤ 7 * (T - 7) := by omega
    have hw := Nat.pow_le_pow_left hweight 2
    have hs := Nat.pow_le_pow_left hshrink 21
    rw [mul_pow, mul_pow] at hw hs
    apply Nat.le_of_mul_le_mul_left (c := 64 ^ 2 * 7 ^ 21) _ (by positivity)
    calc 64 ^ 2 * 7 ^ 21 * ((R + 1 + 64) ^ 2 * 16 ^ (R + 1))
        = (64 ^ 2 * (R + 1 + 64) ^ 2) * (16 ^ R * (16 * 7 ^ 21)) := by ring
      _ ≤ (65 ^ 2 * (R + 64) ^ 2) * (16 ^ R * (16 * 7 ^ 21)) := Nat.mul_le_mul_right _ hw
      _ = ((R + 64) ^ 2 * 16 ^ R) * (65 ^ 2 * 16 * 7 ^ 21) := by ring
      _ ≤ (2 ^ 28 * (T - T / 8 - 7) ^ 21) * (64 ^ 2 * 8 ^ 21) := Nat.mul_le_mul hpow (by norm_num)
      _ = (64 ^ 2 * 2 ^ 28) * (8 ^ 21 * (T - T / 8 - 7) ^ 21) := by ring
      _ ≤ (64 ^ 2 * 2 ^ 28) * (7 ^ 21 * (T - 7) ^ 21) := Nat.mul_le_mul_left _ hs
      _ = 64 ^ 2 * 7 ^ 21 * (2 ^ 28 * (T - 7) ^ 21) := by ring

/-- The extra square pays for the length of the cycle and of the table in a slot. -/
theorem Sch.exists_weighted (α : Type) [DecidableEq α] [Fintype α] (T : ℕ) :
    ∃ R, Sch α T R ∧ R ≤ T ∧ (1 ≤ T → 1 ≤ R) ∧
      (R + 64) ^ 2 * 16 ^ R ≤ 2 ^ 28 * (max 2 (T - 7)) ^ 21 := by
  obtain ⟨R, hsch, hRT, hpos, _, hw⟩ := Sch.exists_bounds α T
  exact ⟨R, hsch, hRT, hpos, hw⟩

/-- The unweighted bound on the number of servers. -/
theorem Sch.exists (α : Type) [DecidableEq α] [Fintype α] (T : ℕ) :
    ∃ R, Sch α T R ∧ R ≤ T ∧ (1 ≤ T → 1 ≤ R) ∧
      16 ^ R ≤ 16 ^ 8 * (max 1 (T - 7)) ^ 21 := by
  obtain ⟨R, hsch, hRT, hpos, hw⟩ := Sch.exists_weighted α T
  refine ⟨R, hsch, hRT, hpos, ?_⟩
  by_cases h8 : T ≤ 8
  · calc 16 ^ R ≤ 16 ^ 8 := Nat.pow_le_pow_right (by norm_num) (hRT.trans h8)
      _ ≤ 16 ^ 8 * (max 1 (T - 7)) ^ 21 :=
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)))
  · rw [max_eq_right (by omega : 2 ≤ T - 7)] at hw
    rw [max_eq_right (by omega : 1 ≤ T - 7)]
    calc 16 ^ R ≤ (R + 64) ^ 2 * 16 ^ R := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 2 ^ 28 * (T - 7) ^ 21 := hw
      _ ≤ 16 ^ 8 * (T - 7) ^ 21 := Nat.mul_le_mul_right _ (by norm_num)

end Retrieval
end CDS
