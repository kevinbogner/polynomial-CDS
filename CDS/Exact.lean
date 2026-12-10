module

public import CDS.Amplify
public import CDS.Guess

@[expose] public section

/-! From constant error to perfect disclosure. A protocol with both errors at
most `1 / 100` is amplified with a code, its bad tapes are replaced, and the
hidden guess of the input of Bob removes the remaining privacy error. -/
noncomputable section

namespace CDS
open scoped BigOperators Classical

namespace Exact

variable {X Y R A B GA GB : Type}

theorem embed_injective (eA : A ↪ GA) (eB : B ↪ GB) :
    Function.Injective (fun v : A × B => (eA v.1, eB v.2)) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [Prod.mk.injEq] at h
  rw [eA.injective h.1, eB.injective h.2]

variable [AddCommGroup GA] [AddCommGroup GB]

/-- The two messages as shares in a product of two groups: the sum of the
shares is the pair of the two messages. -/
def shares (p : Protocol X Y R A B) (eA : A ↪ GA) (eB : B ↪ GB) :
    Guess.Shares X Y R (GA × GB) where
  alice x s r := (eA (p.alice x s r), 0)
  bob y r := (0, eB (p.bob y r))
  decode x y := Function.extend (fun v : A × B => (eA v.1, eB v.2))
    (fun v => p.decode x y v.1 v.2) (fun _ => 0)

theorem ordinary_eq (p : Protocol X Y R A B) (eA : A ↪ GA) (eB : B ↪ GB) (x : X) (y : Y)
    (s : Bit) (r : R) :
    Guess.ordinary (shares p eA eB) x y s r = (eA (p.alice x s r), eB (p.bob y r)) := by
  simp [Guess.ordinary, shares]

/-- A protocol that never errs and whose privacy error `δ` satisfies
`(|Y| - 1) δ ≤ 1` becomes perfect under the hidden guess. -/
theorem perfect [Fintype Y] [Fintype R] [Nonempty R] [Fintype A] [Fintype B] [Fintype GA]
    [Fintype GB] (p : Protocol X Y R A B) (eA : A ↪ GA) (eB : B ↪ GB) (f : X → Y → Bool) (δ : ℝ)
    (hc : ∀ x y, f x y = true → ∀ s r, p.decode x y (p.alice x s r) (p.bob y r) = s)
    (hp : ∀ x y, f x y = false → distance (p.view x y 1) (p.view x y 0) ≤ δ)
    (hδ : ((Fintype.card Y : ℝ) - 1) * δ ≤ 1) :
    ∃ target, (Guess.protocol (shares p eA eB) target).Perfect f := by
  have hord : ∀ x y s, Guess.ordinary (shares p eA eB) x y s =
      fun r => (fun v : A × B => (eA v.1, eB v.2)) (p.view x y s r) := by
    intro x y s
    funext r
    exact ordinary_eq p eA eB x y s r
  have hex : ∀ x y, f x y = false →
      (Fintype.card Y - 1) * excess (Guess.ordinary (shares p eA eB) x y 1)
        (Guess.ordinary (shares p eA eB) x y 0) ≤ Nat.card R := by
    intro x y hxy
    have hd : distance (Guess.ordinary (shares p eA eB) x y 1)
        (Guess.ordinary (shares p eA eB) x y 0) ≤ δ := by
      rw [hord, hord]
      exact (distance_map (fun v : A × B => ((eA v.1, eB v.2) : GA × GB)) (p.view x y 1)
        (p.view x y 0)).trans (hp x y hxy)
    rw [distance_eq_excess] at hd
    have hY : 1 ≤ Fintype.card Y := Fintype.card_pos_iff.mpr ⟨y⟩
    have hR : (0 : ℝ) < Nat.card R := by
      rw [Nat.card_eq_fintype_card]
      exact_mod_cast Fintype.card_pos
    have hJ : ((Fintype.card Y - 1 : ℕ) : ℝ) = (Fintype.card Y : ℝ) - 1 := by
      rw [Nat.cast_sub hY, Nat.cast_one]
    have hJ0 : (0 : ℝ) ≤ (Fintype.card Y : ℝ) - 1 := by
      rw [← hJ]
      positivity
    have h2 := (mul_le_mul_of_nonneg_left hd hJ0).trans hδ
    rw [← mul_div_assoc, div_le_one hR, ← hJ] at h2
    exact_mod_cast h2
  obtain ⟨target, htrue, hfalse⟩ := Guess.targets (shares p eA eB) f (Fintype.card Y - 1) hex
  refine ⟨target, Guess.perfect (shares p eA eB) target f ?_ htrue hfalse⟩
  intro x y hxy s r
  rw [ordinary_eq]
  change Function.extend (fun v : A × B => (eA v.1, eB v.2)) (fun v => p.decode x y v.1 v.2)
    (fun _ => 0) ((fun v : A × B => (eA v.1, eB v.2)) (p.alice x s r, p.bob y r)) = s
  rw [(embed_injective eA eB).extend_apply]
  exact hc x y hxy s r

/-- The two numerical conditions: most tapes are good after amplification,
and the privacy error after the replacement is below the threshold of the
hidden guess. -/
theorem numbers (n : ℕ) :
    2 * ((2 : ℝ) ^ n * 2 ^ n) * (1 / 2 ^ (10 * (n + 1))) < 1 ∧
    ((2 : ℝ) ^ n - 1) * (1 / 2 ^ (10 * (n + 1)) +
      2 * (2 * ((2 : ℝ) ^ n * 2 ^ n) * (1 / 2 ^ (10 * (n + 1))))) < 1 := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 ^ n := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := hN ▸ one_le_pow₀ (by norm_num)
  have hpow : (2 : ℝ) ^ (10 * (n + 1)) = 1024 * N ^ 10 := by
    rw [hN, ← pow_mul, mul_add, pow_add, mul_comm n 10]
    norm_num
    ring
  rw [← hN, hpow]
  have h1 : N ≤ N ^ 2 := le_self_pow₀ hN1 (by norm_num)
  have h2 : N ^ 2 ≤ N ^ 10 := pow_le_pow_right₀ hN1 (by norm_num)
  have h3 : N ^ 3 ≤ N ^ 10 := pow_le_pow_right₀ hN1 (by norm_num)
  have hpos : (0 : ℝ) < 1024 * N ^ 10 := by positivity
  have h10 : (0 : ℝ) ≤ N ^ 10 := by positivity
  constructor
  · rw [mul_one_div, div_lt_one hpos]
    nlinarith
  · have hform : (N - 1) * (1 / (1024 * N ^ 10) + 2 * (2 * (N * N) * (1 / (1024 * N ^ 10)))) =
        (N - 1) * (1 + 4 * N ^ 2) / (1024 * N ^ 10) := by
      field_simp
      ring
    rw [hform, div_lt_one hpos]
    nlinarith

theorem card_word (a : ℕ) : Fintype.card (Word a) = 2 ^ a := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem card_words (l a : ℕ) : Nat.card (Fin l → Word a) = 2 ^ (l * a) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, card_word, Fintype.card_fin, ← pow_mul,
    mul_comm]

end Exact

end CDS
