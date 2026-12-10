module

public import Mathlib

@[expose] public section

/-! Block sizes for the pulse-and-background construction in Section 3. -/
noncomputable section

namespace CDS.Pulse

/-- On a yes-input, two of the labelings satisfying the chosen edge close. -/
def hitRate (m : ℕ) : ℝ := 4 / (2 : ℝ) ^ m

def blocks (m : ℕ) : ℕ := ⌈Real.log 100 / hitRate m⌉₊

/-- The least power of two at least `10000 * m * T`. -/
def slots (m T : ℕ) : ℕ := 2 ^ Nat.clog 2 (10000 * m * T)

theorem blocks_pos (m : ℕ) : 0 < blocks m := by
  apply Nat.ceil_pos.mpr
  exact div_pos (Real.log_pos (by norm_num)) (by unfold hitRate; positivity)

theorem miss_le (m : ℕ) (hm : 2 ≤ m) :
    (1 - hitRate m) ^ blocks m ≤ 1 / 100 := by
  have ha : 0 < hitRate m := by unfold hitRate; positivity
  have ha1 : hitRate m ≤ 1 := by
    unfold hitRate
    apply (div_le_one (by positivity)).mpr
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hT := (div_le_iff₀ ha).mp (Nat.le_ceil (Real.log 100 / hitRate m))
  calc (1 - hitRate m) ^ blocks m
      ≤ (Real.exp (-hitRate m)) ^ blocks m := by
        apply pow_le_pow_left₀ (by linarith)
        linarith [Real.add_one_le_exp (-hitRate m)]
    _ = Real.exp (-(blocks m * hitRate m)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-Real.log 100) := Real.exp_le_exp.mpr (neg_le_neg hT)
    _ = 1 / 100 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

theorem blocks_le (m : ℕ) : blocks m ≤ 2 * 2 ^ m := by
  have hlog : Real.log 100 ≤ 8 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    calc (100 : ℝ) ≤ 2 ^ 8 := by norm_num
      _ ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
      _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
  apply Nat.ceil_le.mpr
  unfold hitRate
  push_cast
  rw [div_div_eq_mul_div]
  apply (div_le_iff₀ (by norm_num)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hlog (show 0 ≤ (2 : ℝ)^m by positivity)]

theorem slots_lower (m T : ℕ) : 10000 * m * T ≤ slots m T :=
  Nat.le_pow_clog (by norm_num) _

theorem slots_minimal (m T k : ℕ) (hk : 10000 * m * T ≤ 2 ^ k) : slots m T ≤ 2 ^ k :=
  Nat.pow_le_pow_right (by norm_num) (Nat.clog_le_of_le_pow hk)

/-- The selected block sizes give at most `2^16 * m * 4^m` slots in total. -/
theorem total_slots_le (k m : ℕ) (hm : m = 2 ^ k) :
    blocks m * slots m (blocks m) ≤ 2 ^ 16 * m * 4 ^ m := by
  have hupper : slots m (blocks m) ≤ 2 ^ (15 + k + m) := by
    apply slots_minimal
    calc 10000 * m * blocks m ≤ 10000 * m * (2 * 2 ^ m) :=
          Nat.mul_le_mul_left _ (blocks_le m)
      _ ≤ 2 ^ (15 + k + m) := by
        rw [pow_add, pow_add, ← hm]
        nlinarith [Nat.zero_le (m * 2 ^ m)]
  calc blocks m * slots m (blocks m) ≤ (2 * 2 ^ m) * 2 ^ (15 + k + m) :=
        Nat.mul_le_mul (blocks_le m) hupper
    _ = 2 ^ 16 * m * 4 ^ m := by
      rw [pow_add, pow_add, ← hm, show 4 ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
      ring

/-- The sharper resource estimate in Section 3, with the additive constant in
the server bound made explicit so that the estimate also applies at `n = 1`. -/
def sharpBound (n : ℕ) : ℝ :=
  2 ^ 44 * (n : ℝ) ^ (2 + Real.logb (8/7) 16) * (6 + Real.logb (8/7) n) ^ 2

theorem server_bound {R n : ℕ} (hn : 1 ≤ n) (hRn : R ≤ n)
    (h : (8/7 : ℝ)^R ≤ (8/7 : ℝ)^6 * (max 2 (n-7) : ℕ)) :
    (R : ℝ) ≤ 6 + Real.logb (8/7) n := by
  by_cases hn2 : 2 ≤ n
  · have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hmax : max 2 (n - 7) ≤ n := max_le hn2 (Nat.sub_le _ _)
    have hpow : (8/7 : ℝ)^R ≤ (8/7 : ℝ)^6 * n := h.trans (by gcongr)
    have hlog := Real.logb_le_logb_of_le (b := 8/7) (by norm_num) (by positivity) hpow
    rw [Real.logb_mul (by positivity) hnpos.ne', Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at hlog
    simpa using hlog
  · obtain rfl : n = 1 := by omega
    simpa using (show (R : ℝ) ≤ 6 by exact_mod_cast (show R ≤ 6 by omega))

theorem sharpCost {n R : ℕ} (hn : 1 ≤ n) (hR : (R : ℝ) ≤ 6 + Real.logb (8/7) n) :
    (2^20 * (R^2 * 16^R) * n^2 : ℕ) ≤ sharpBound n := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hchange : (16 : ℝ) ^ Real.logb (8/7) n = (n : ℝ) ^ Real.logb (8/7) 16 := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hnpos]
    unfold Real.logb
    congr 1
    ring
  have hpow : (16 : ℝ) ^ R ≤ (16 : ℝ) ^ (6 : ℕ) * (n : ℝ) ^ Real.logb (8/7) 16 := by
    calc (16 : ℝ)^R = (16 : ℝ)^(R : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (16 : ℝ)^(6 + Real.logb (8/7) n) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hR
      _ = _ := by rw [Real.rpow_add (by norm_num), hchange]; norm_num
  have hR2 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) R) hR 2
  unfold sharpBound
  rw [Real.rpow_add hnpos]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_ofNat]
  calc (2:ℝ)^20 * ((R:ℝ)^2 * 16^R) * (n:ℝ)^2
      ≤ 2^20 * ((6 + Real.logb (8/7) n)^2 * (16^6 * (n:ℝ)^Real.logb (8/7) 16)) * (n:ℝ)^2 := by gcongr
    _ = _ := by ring

theorem exponent_lt : 2 + Real.logb (8/7) 16 < 23 := by
  have he : Real.logb (8/7) 16 < 21 := by
    apply (Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)).mpr
    norm_num
  linarith

open Filter Asymptotics in
/-- The order of growth stated in Section 3, with natural logarithms. -/
theorem sharpBound_isBigO :
    sharpBound =O[atTop] (fun n : ℕ => (n : ℝ) ^ (2 + Real.logb (8/7) 16) * (Real.log n)^2) := by
  refine isBigO_iff.mpr ⟨2^44 * 49 / (Real.log (8/7))^2, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have h : 1 ≤ Real.logb (8/7) n := by
    calc 1 = Real.logb (8/7) (8/7) := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb (8/7) n := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have h2 : (6 + Real.logb (8/7) n)^2 ≤ (7 * Real.logb (8/7) n)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  simp only [sharpBound, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤
    (2:ℝ)^44 * (n:ℝ)^(2 + Real.logb (8/7) 16) * (6 + Real.logb (8/7) n)^2),
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(2 + Real.logb (8/7) 16) * (Real.log n)^2)]
  calc 2^44 * (n:ℝ)^(2 + Real.logb (8/7) 16) * (6 + Real.logb (8/7) n)^2
      ≤ 2^44 * (n:ℝ)^(2 + Real.logb (8/7) 16) * (7 * Real.logb (8/7) n)^2 := by gcongr
    _ = _ := by unfold Real.logb; ring

end CDS.Pulse
