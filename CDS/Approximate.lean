module

public import CDS.Slot
public import CDS.PulseParameters
public import CDS.Blocks
public import CDS.Variation
public import CDS.Chain

@[expose] public section

/-! The cycle protocol. A retrieval scheme with one-bit answers that add up
to `1 + f(x, y)` is placed on the sites of a cycle. The tape consists of `T`
blocks of `M` slots. For the secret `1`, one slot of each block is a pulse.
All other slots are backgrounds. The referee outputs `1` if the labeling of
some slot closes. With the block count and the power-of-two slot count
of Section 3, both errors are at most `1 / 100`. -/
noncomputable section

namespace CDS
open scoped BigOperators Classical
open Finset

/-- A retrieval scheme on the `m` sites of the cycle. Bob knows the queries,
Alice the answers. -/
structure Sites (X Y : Type) (m : ℕ) (G : Type) where
  qry : Y → Fin m → G ≃ G
  ans : X → Fin m → G → Bit

variable {X Y G : Type} {m : ℕ} [NeZero m]

/-- The cycle protocol with `T` blocks of `M` slots. -/
def Sites.protocol (S : Sites X Y m G) (T M : ℕ) :
    Protocol X Y (Blocks.Tape T M (Slot.Tape m G)) (Fin T → Fin M → Fin m → Bit)
      (Fin T → Fin M → G) where
  alice x s t b j := Slot.lab (S.ans x) (if s = 1 ∧ j = (t b).1 then 0 else 1) ((t b).2 j)
  bob y t b j := Slot.seed (S.qry y) ((t b).2 j)
  decode x y α β :=
    if ∃ b j, Cycle.Closes (Slot.answers (S.qry y) (S.ans x) (β b j)) (α b j) then 1 else 0

/-- On a yes-input, decoding secret one fails precisely when all pulses miss. -/
theorem Sites.miss_one [Fintype G] [Nonempty G] (S : Sites X Y m G) {T M : ℕ} [NeZero M]
    (hm : 2 ≤ m) (x : X) (y : Y) (hyes : ∀ β, ∑ K, Slot.answers (S.qry y) (S.ans x) β K = 0) :
    prob (fun t => (S.protocol T M).decode x y ((S.protocol T M).alice x 1 t)
      ((S.protocol T M).bob y t) ≠ 1) = (1 - Pulse.hitRate m)^T := by
  have event : (fun t => (S.protocol T M).decode x y ((S.protocol T M).alice x 1 t)
      ((S.protocol T M).bob y t) ≠ 1) =
      fun t => ∀ b, ¬ Slot.Hit (S.qry y) (S.ans x) ((t b).2 (t b).1) := by
    funext t
    apply propext
    unfold Sites.protocol
    dsimp only
    constructor
    · intro herr b hhit
      apply herr
      refine ite_eq_left ⟨b, (t b).1, ?_⟩
      simpa only [Slot.Hit, and_self, eq_self, ite_true] using hhit
    · intro hmiss
      rw [ite_eq_right]
      · decide
      · rintro ⟨b,j,hc⟩
        by_cases hj : j = (t b).1
        · subst j
          exact hmiss b (by simpa only [Slot.Hit, and_self, eq_self, ite_true] using hc)
        · simp only [eq_self, true_and, hj, ite_false] at hc
          exact Slot.not_closes_background hm (S.qry y) (S.ans x) _ hc
  rw [event, Blocks.prob_all_miss, Slot.hit_prob_exact hm (S.qry y) (S.ans x) hyes]
  rfl

/-- The correctness error on a pair of inputs where the answers add up to
zero. -/
theorem Sites.correct [Fintype G] [Nonempty G] (S : Sites X Y m G) {T M : ℕ} [NeZero M]
    (hm : 2 ≤ m) (hT : T = Pulse.blocks m) (x : X) (y : Y)
    (hyes : ∀ β, ∑ K, Slot.answers (S.qry y) (S.ans x) β K = 0) (s : Bit) :
    mass (fun t => decide ((S.protocol T M).decode x y ((S.protocol T M).alice x s t)
      ((S.protocol T M).bob y t) ≠ s)) true ≤ 1 / 100 := by
  rw [mass_eq_prob]
  rcases bit_cases s with rfl | rfl
  · -- the secret `0`: every slot is a background, and no background closes
    refine le_trans (prob_mono (F := fun _ => False) ?_) (by rw [prob_false]; norm_num)
    intro t herr
    apply herr
    unfold Sites.protocol
    dsimp only
    refine ite_eq_right ?_
    rintro ⟨b, j, hc⟩
    have h01 : ¬ ((0 : Bit) = 1 ∧ j = (t b).1) := fun h => absurd h.1 (by decide)
    rw [ite_eq_right h01] at hc
    exact Slot.not_closes_background hm (S.qry y) (S.ans x) ((t b).2 j) hc
  · rw [S.miss_one hm x y hyes, hT]
    exact Pulse.miss_le m hm

/-- The two messages of all slots from the views of all slots. -/
def unzip {T M : ℕ} {U V : Type} (W : Fin T → Fin M → U × V) :
    (Fin T → Fin M → U) × (Fin T → Fin M → V) :=
  (fun b j => (W b j).1, fun b j => (W b j).2)

/-- The probability-law bound for the full transcript in Section 3, for any
positive slot count. -/
theorem Sites.block_tv [Fintype G] [Nonempty G] (S : Sites X Y m G) {T M : ℕ} [NeZero M]
    (hm : 2 ≤ m) (x : X) (y : Y)
    (hno : ∀ β, ∑ K, Slot.answers (S.qry y) (S.ans x) β K = 1) :
    distance ((S.protocol T M).view x y 0) ((S.protocol T M).view x y 1) ≤
      Real.sqrt ((1 + (m : ℝ) / M) ^ T - 1) / 2 ∧
    Real.sqrt ((1 + (m : ℝ) / M) ^ T - 1) / 2 ≤
      Real.sqrt (Real.exp ((T : ℝ) * m / M) - 1) / 2 := by
  constructor
  swap
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.sqrt_le_sqrt
    apply sub_le_sub_right
    calc (1 + (m : ℝ) / M) ^ T ≤ Real.exp ((m : ℝ) / M) ^ T := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp ((m : ℝ) / M)]
      _ = Real.exp ((T : ℝ) * m / M) := by rw [← Real.exp_nat_mul, mul_div_assoc]
  obtain ⟨L, -, hLc, hL⟩ := Slot.ratio hm (S.qry y) (S.ans x) hno
  have hb := Blocks.blocks_bound (T := T) (M := M) (Slot.view (S.qry y) (S.ans x) 0)
    (Slot.view (S.qry y) (S.ans x) 1) L ((m : ℝ) - 1) hLc hL
  have h0 : (S.protocol T M).view x y 0 = fun t =>
      unzip (Blocks.view0 (Slot.view (S.qry y) (S.ans x) 1) t) := by
    funext t
    unfold Protocol.view Sites.protocol unzip Blocks.view0 Slot.view
    dsimp only
    refine Prod.ext ?_ rfl
    funext b j
    have h01 : ¬ ((0 : Bit) = 1 ∧ j = (t b).1) := fun h => absurd h.1 (by decide)
    dsimp only
    rw [ite_eq_right h01]
  have h1 : (S.protocol T M).view x y 1 = fun t =>
      unzip (Blocks.view1 (Slot.view (S.qry y) (S.ans x) 0)
        (Slot.view (S.qry y) (S.ans x) 1) t) := by
    funext t
    unfold Protocol.view Sites.protocol unzip Blocks.view1 Slot.view
    dsimp only
    refine Prod.ext ?_ ?_
    · funext b j
      dsimp only
      by_cases hj : j = (t b).1
      · have h11 : ((1 : Bit) = 1 ∧ j = (t b).1) := ⟨rfl, hj⟩
        rw [ite_eq_left h11, ite_eq_left hj]
      · have h11 : ¬ ((1 : Bit) = 1 ∧ j = (t b).1) := fun h => hj h.2
        rw [ite_eq_right h11, ite_eq_right hj]
    · funext b j
      dsimp only
      by_cases hj : j = (t b).1
      · rw [ite_eq_left hj]
      · rw [ite_eq_right hj]
  rw [h0, h1]
  refine (distance_map (unzip (T := T) (M := M))
    (Blocks.view0 (Slot.view (S.qry y) (S.ans x) 1))
    (Blocks.view1 (Slot.view (S.qry y) (S.ans x) 0) (Slot.view (S.qry y) (S.ans x) 1))).trans ?_
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hbase0 : (0 : ℝ) ≤ 1 + ((m : ℝ) - 1 - 1) / M := by
    have : (0 : ℝ) ≤ ((m : ℝ) - 1 - 1) / M := div_nonneg (by linarith) hMpos.le
    linarith
  have hbase : 1 + ((m : ℝ) - 1 - 1) / M ≤ 1 + (m : ℝ) / M := by
    have := div_le_div_of_nonneg_right (show (m : ℝ) - 1 - 1 ≤ m by linarith) hMpos.le
    linarith
  unfold distance
  exact div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le (hb.trans
    (sub_le_sub_right (pow_le_pow_left₀ hbase0 hbase T) _))) (by norm_num)

/-- Choosing at least `10000 * m * T` slots per block suffices for privacy. -/
theorem Sites.private [Fintype G] [Nonempty G] (S : Sites X Y m G) {T M : ℕ} [NeZero M]
    (hm : 2 ≤ m) (hMT : 10000 * m * T ≤ M) (x : X) (y : Y)
    (hno : ∀ β, ∑ K, Slot.answers (S.qry y) (S.ans x) β K = 1) :
    distance ((S.protocol T M).view x y 0) ((S.protocol T M).view x y 1) ≤ 1 / 100 := by
  apply (S.block_tv hm x y hno).1.trans
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hMreal : (10000 : ℝ) * m * T ≤ M := by exact_mod_cast hMT
  have hTx : (T : ℝ) * ((m : ℝ) / M) ≤ 1 / 4096 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hMpos (by norm_num)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) T)]
  have hx0 : (0 : ℝ) ≤ (m : ℝ) / M := by positivity
  have hpow := pow_le_inv ((m : ℝ) / M) hx0 T (lt_of_le_of_lt hTx (by norm_num))
  have hupper : (1 + (m : ℝ) / M) ^ T ≤ 1 / (1 - 1 / 4096) :=
    hpow.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hsmall : (1 + (m : ℝ) / M)^T - 1 ≤ (1/50 : ℝ)^2 := by linarith
  have hsqrt := (Real.sqrt_le_left (show 0 ≤ (1/50:ℝ) by norm_num)).mpr hsmall
  linarith

/-- Both errors of the cycle protocol are at most `1 / 100`. -/
theorem Sites.errors [Fintype G] [Nonempty G] (S : Sites X Y m G) {T M : ℕ} [NeZero M]
    (f : X → Y → Bool) (hm : 2 ≤ m) (hT : T = Pulse.blocks m) (hMT : 10000 * m * T ≤ M)
    (hpar : ∀ x y β, ∑ K, Slot.answers (S.qry y) (S.ans x) β K = 1 + bit (f x y)) :
    (S.protocol T M).Errors f (1 / 100) := by
  constructor
  · intro x y hxy s
    refine S.correct hm hT x y (fun β => ?_) s
    rw [hpar, hxy]
    decide
  · intro x y hxy
    refine S.private hm hMT x y (fun β => ?_)
    rw [hpar, hxy]
    decide

/-! The sites for a predicate on two inputs of `n` bits. The input of Bob is
an address, the set of its positions that are one. The input of Alice gives
a table that holds `1 + f(x, y)` at the address of `y`. A retrieval scheme
for the functions of the address gives the queries and the answers. -/

/-- The address of an input: the set of its positions that are one. -/
def addr {n : ℕ} (y : Input n) : Finset (Fin n) := Finset.univ.filter fun i => y i = true

/-- The table of Alice. At the address of `y` it holds `1 + f(x, y)`. -/
def table {n : ℕ} (f : Input n → Input n → Bool) (x : Input n) : Finset (Fin n) → Bit :=
  fun a => 1 + bit (f x fun i => decide (i ∈ a))

theorem table_addr {n : ℕ} (f : Input n → Input n → Bool) (x y : Input n) :
    table f x (addr y) = 1 + bit (f x y) := by
  have h : (fun i => decide (i ∈ addr y)) = y := by
    funext i
    simp [addr]
  unfold table
  rw [h]

/-- The servers of a retrieval scheme as some of the sites of the cycle.
Every other site answers zero. -/
def Sites.ofScheme {n : ℕ} {S : Type} [Fintype S]
    (p : Retrieval.DegScheme (Fin n) n S G) (ι : S ↪ Fin m)
    (f : Input n → Input n → Bool) : Sites (Input n) (Input n) m G where
  qry y i := if h : ∃ s, ι s = i then p.query (addr y) h.choose else Equiv.refl G
  ans x i γ := if h : ∃ s, ι s = i then p.answer (table f x) h.choose γ else 0

omit [NeZero m] in
/-- The answers of the sites add up to `1 + f(x, y)`. -/
theorem Sites.ofScheme_parity {n : ℕ} {S : Type} [Fintype S]
    (p : Retrieval.DegScheme (Fin n) n S G) (ι : S ↪ Fin m)
    (f : Input n → Input n → Bool) (x y : Input n) (β : G) :
    ∑ K, Slot.answers ((Sites.ofScheme p ι f).qry y) ((Sites.ofScheme p ι f).ans x) β K =
      1 + bit (f x y) := by
  have hdeg : Retrieval.Deg (table f x) n := by
    intro a ha
    have hle := Finset.card_le_univ a
    rw [Fintype.card_fin] at hle
    omega
  rw [← table_addr f x y, ← p.parity (table f x) hdeg (addr y) β]
  symm
  refine Fintype.sum_of_injective ι ι.injective _ _ ?_ ?_
  · intro t ht
    have hno : ¬ ∃ s, ι s = t := by simpa [Set.mem_range] using ht
    simp [Slot.answers, Sites.ofScheme, hno]
  · intro s
    simp [Slot.answers, Sites.ofScheme]

/-- The number of tapes: with `m = 2 ^ k` sites and `M = 2 ^ μ` slots in a
block, the tape has `T (μ + M (k + g + (m - 1)))` fair bits. -/
theorem tape_count (T M d k μ g M' m' : ℕ) (hm : m' = 2 ^ k) (hM : M' = 2 ^ μ) :
    (M' * ((m' * 2 ^ g) * 2 ^ d) ^ M) ^ T = 2 ^ (T * (μ + M * (k + g + d))) := by
  subst hm hM
  ring

end CDS
