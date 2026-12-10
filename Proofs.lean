import CDS.Approximate
import CDS.Exact
import CDS.ZeroCommunication
import CDS.QuantumMeasure
import CDS.QuantumPadCompilation
import CDS.QuantumReduction

/-! The proofs of the statements of `Statement.lean`.

* Theorem 1. Each of the `R` PIR tables contains the square-free monomials of
  degree at most two. The cycle has the least power-of-two length `m ≥ R + 1`.
  A pulse closes with probability `4/2^m`, and the block and slot counts are
  those of Section 3. The logarithmic server bound gives the sharper cost
  estimate there, and an integer bound gives the explicit degree-23 polynomial.
* Theorem 2. `Code.exists_nested` gives the code, `Protocol.amplify_correct`
  and `Protocol.amplify_private` lower both errors to `2 ^ (-10 (n + 1))`,
  `Protocol.exists_replace` removes the correctness error, and
  `Exact.perfect` removes the privacy error with the hidden guess.
* Corollary 3. Theorem 2 applied to the protocol of Theorem 1.
* Corollary 4. Private Pauli encryption, exact routing and the two-router measurement circuit.
* Proposition 5. Direct bit amplification, hidden-guess privacy repair,
  Pauli-key encryption and two local channel complementations. -/
noncomputable section

namespace CDS
open scoped BigOperators Classical

/-- The protocol of Section 3 satisfies both its logarithmic cost estimate and
the explicit polynomial used in Corollary 3. -/
theorem approximateDisclosure_bounds (n : ℕ) (hn : 1 ≤ n) (f : Input n → Input n → Bool) :
    ∃ (R A B : Type) (_ : Fintype A) (_ : Fintype B)
      (p : Protocol (Input n) (Input n) R A B) (r a b : ℕ),
      p.Errors f (1 / 100) ∧ p.Bits r a b ∧
      a + b ≤ 2 ^ 54 * n ^ 23 ∧ r ≤ 2 ^ 54 * n ^ 23 ∧
      (max (a + b) r : ℕ) ≤ Pulse.sharpBound n := by
  -- the retrieval scheme for addresses of `n` bits
  obtain ⟨R, ⟨answers⟩, hRn, hR1, hlog, hpow⟩ := Retrieval.Sch.exists_bounds (Fin n) n
  have hR1 := hR1 hn
  -- the sites: `2 ^ k` with `k` the least number such that `R + 1 ≤ 2 ^ k`
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.clog 2 (R + 1) := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by
    rw [hk]
    exact Nat.clog_pos (by norm_num) (by omega)
  have hSk : R + 1 ≤ 2 ^ k := by
    rw [hk]
    exact Nat.le_pow_clog (by norm_num) _
  have hpred : 2 ^ k.pred ≤ R := by
    have hlt := Nat.pow_pred_clog_lt_self 2 (show 1 < R + 1 by omega)
    rw [← hk] at hlt
    omega
  have hQ : 2 ^ k ≤ 2 * R := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.pred_succ] at hpred
    rw [pow_succ]
    omega
  let m := 2 ^ k
  have hm : m = 2 ^ k := rfl
  have hm2 : 2 ≤ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
  have hmR : m ≤ 2 * R := hQ
  have hkm : k ≤ m := Nat.lt_two_pow_self.le
  have hcycle : 4 ^ m ≤ 16 ^ R := by
    calc 4 ^ m ≤ 4 ^ (2 * R) := Nat.pow_le_pow_right (by norm_num) hmR
      _ = 16 ^ R := by rw [pow_mul]; norm_num
  have hweight : R ^ 2 * 16 ^ R ≤ 2 ^ 28 * n ^ 21 := by
    by_cases hn2 : 2 ≤ n
    · calc R ^ 2 * 16 ^ R ≤ (R + 64) ^ 2 * 16 ^ R := by gcongr; omega
        _ ≤ 2 ^ 28 * (max 2 (n - 7)) ^ 21 := hpow
        _ ≤ 2 ^ 28 * n ^ 21 := by gcongr; exact max_le hn2 (Nat.sub_le n 7)
    · have hnone : n = 1 := by omega
      have hRone : R = 1 := by omega
      rw [hnone, hRone]
      norm_num
  have : NeZero m := ⟨by omega⟩
  let G := Fin R → Retrieval.Tab (Fin n)
  let : Fintype G := inferInstanceAs (Fintype (Fin R → Retrieval.Tab (Fin n)))
  let : Nonempty G := inferInstanceAs (Nonempty (Fin R → Retrieval.Tab (Fin n)))
  let p : Retrieval.DegScheme (Fin n) n (Fin (R+1)) G := answers.toScheme
  let ι : Fin (R+1) ↪ Fin m := Fin.castLEEmb hSk
  let T := Pulse.blocks m
  let μ := Nat.clog 2 (10000 * m * T)
  let M := Pulse.slots m T
  have hMμ : M = 2 ^ μ := rfl
  have : NeZero M := ⟨by rw [hMμ]; positivity⟩
  let g := R * Retrieval.tableBits n
  have hG' : Fintype.card G = 2 ^ g := by
    change Fintype.card (Fin R → Retrieval.Tab (Fin n)) = 2 ^ g
    rw [Fintype.card_fun, Retrieval.card_tab, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    simp [g, Nat.mul_comm]
  have htable : Retrieval.tableBits n ≤ 3 * (n * n) := by
    unfold Retrieval.tableBits
    have hc := Nat.choose_le_pow n 2
    nlinarith [Nat.mul_le_mul_right n hn, Nat.mul_self_le_mul_self hn]
  have hg : g ≤ 3 * (R * (n * n)) := by
    calc g ≤ R * (3 * (n * n)) := Nat.mul_le_mul_left _ htable
      _ = _ := by ring
  have hRn2 : R ≤ R * (n * n) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hn hn)
  have hslot : 1 + k + g + m ≤ 8 * (R * (n * n)) := by omega
  have hcost : T * M * (1 + k + g + m) ≤ 2^20 * (R^2 * 16^R) * n^2 := by
    calc T * M * (1 + k + g + m)
        ≤ (2^16 * m * 4^m) * (8 * (R * (n * n))) :=
          Nat.mul_le_mul (Pulse.total_slots_le k m hm) hslot
      _ ≤ (2^16 * (2 * R) * 16^R) * (8 * (R * (n * n))) := by gcongr
      _ = _ := by ring
  have hpoly : 2^20 * (R^2 * 16^R) * n^2 ≤ 2^54 * n^23 := by
    calc 2^20 * (R^2 * 16^R) * n^2 ≤ 2^20 * (2^28 * n^21) * n^2 := by gcongr
      _ = 2^48 * n^23 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)
  have hab : T * (M * m) + T * (M * g) ≤ T * M * (1 + k + g + m) := by
    calc T * (M * m) + T * (M * g) = T * M * (m + g) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hr : T * (μ + M * (k + g + (m - 1))) ≤ T * M * (1 + k + g + m) := by
    have hμM : μ ≤ M := by rw [hMμ]; exact Nat.lt_two_pow_self.le
    calc T * (μ + M * (k + g + (m - 1))) ≤ T * (M + M * (k + g + m)) := by gcongr; omega
      _ = _ := by ring
  have hsharp := Pulse.sharpCost hn (Pulse.server_bound hn hRn hlog)
  refine ⟨_, _, _, _, _, (Sites.ofScheme p ι f).protocol T M,
    T * (μ + M * (k + g + (m - 1))), T * (M * m), T * (M * g),
    (Sites.ofScheme p ι f).errors f hm2 rfl (Pulse.slots_lower m T) (Sites.ofScheme_parity p ι f),
    ⟨inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩, hab.trans (hcost.trans hpoly),
    hr.trans (hcost.trans hpoly), le_trans (by exact_mod_cast (max_le hab hr).trans hcost) hsharp⟩
  · rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, hG']
    exact tape_count T M (m - 1) k μ g M m hm hMμ
  · rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    refine le_of_eq ?_
    ring
  · rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_fun, Fintype.card_fin, hG']
    refine le_of_eq ?_
    ring

/-- Theorem 1 with an explicit degree-23 polynomial for both resources. -/
theorem approximateDisclosure : ApproximateDisclosure := by
  intro n hn f
  obtain ⟨R, A, B, _, _, p, r, a, b, he, hb, hc, hr, _⟩ := approximateDisclosure_bounds n hn f
  exact ⟨R, A, B, _, _, p, r, a, b, he, hb, hc, hr⟩

/-- Theorem 2 of the paper, with explicit constants. -/
theorem exactFromConstantError : ExactFromConstantError := by
  intro n f R A B instA instB p r a b hbits herr
  obtain ⟨hRfin, -, -, hRcard, hAcard, hBcard⟩ := hbits
  have : Fintype R := Fintype.ofFinite R
  have : Nonempty R := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [Nat.card_of_isEmpty] at hRcard
    exact absurd hRcard.symm (by positivity)
  obtain ⟨nested⟩ := Code.exists_nested (t := 20 * (n + 1)) (by omega)
  let c := nested.toGoodCode
  have hl : 10 * (20 * (n + 1)) = 20 * (10 * (n + 1)) := by ring
  have hN : (Fintype.card (Input n) : ℝ) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  obtain ⟨hnum1, hnum2⟩ := Exact.numbers n
  obtain ⟨p₂, hc₂, hp₂⟩ := (p.amplify c).exists_replace f (1 / 2 ^ (10 * (n + 1)))
    (by positivity)
    (fun x y hxy s => p.amplify_correct c hl x y s (fun b => herr.1 x y hxy b))
    (fun x y hxy => p.amplify_private c hl x y (herr.2 x y hxy))
    (by rw [hN]; exact hnum1)
  rw [hN] at hp₂
  obtain ⟨eA⟩ : Nonempty (A ↪ Word a) := Function.Embedding.nonempty_of_card_le (by
    rw [Exact.card_word, ← Nat.card_eq_fintype_card]
    exact hAcard)
  obtain ⟨eB⟩ : Nonempty (B ↪ Word b) := Function.Embedding.nonempty_of_card_le (by
    rw [Exact.card_word, ← Nat.card_eq_fintype_card]
    exact hBcard)
  obtain ⟨target, hperf⟩ := Exact.perfect p₂
    (Function.Embedding.piCongrRight fun _ : Fin (10 * (20 * (n + 1))) => eA)
    (Function.Embedding.piCongrRight fun _ : Fin (10 * (20 * (n + 1))) => eB) f _ hc₂ hp₂
    (by rw [hN]; exact hnum2.le)
  have hI : Nat.card (Input n) = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hK : Nat.card (Fin (5 * (20 * (n + 1))) → Bit) = 2 ^ (5 * (20 * (n + 1))) := by
    rw [Nat.card_eq_fintype_card]
    exact Exact.card_word _
  have hT : Nat.card (Fin (10 * (20 * (n + 1))) → R) = 2 ^ (10 * (20 * (n + 1)) * r) := by
    rw [Nat.card_fun, hRcard, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul, mul_comm]
  have hBool : Nat.card Bool = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  refine ⟨_, _, _, _,
    n + 2 * (5 * (20 * (n + 1)) + 10 * (20 * (n + 1)) * r) +
      (1 + 2 * (10 * (20 * (n + 1)) * (a + b))),
    2 * (10 * (20 * (n + 1)) * (a + b)), 1 + 10 * (20 * (n + 1)) * (a + b), hperf,
    ⟨inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [Nat.card_prod, hI, hK, hT, hBool, Exact.card_words]
    ring
  · simp only [Nat.card_prod, Exact.card_words]
    refine le_of_eq ?_
    ring
  · simp only [Nat.card_prod, hBool, Exact.card_words]
    refine le_of_eq ?_
    ring
  · refine le_of_eq ?_
    ring
  · have e1 : n + 2 * (5 * (20 * (n + 1)) + 10 * (20 * (n + 1)) * r) +
        (1 + 2 * (10 * (20 * (n + 1)) * (a + b))) =
        201 * (n + 1) + 400 * ((n + 1) * r) + 400 * ((n + 1) * (a + b)) := by ring
    have e2 : 400 * (n + 1) * (r + a + b + 1) =
        400 * (n + 1) + 400 * ((n + 1) * r) + 400 * ((n + 1) * (a + b)) := by ring
    rw [e1, e2]
    generalize (n + 1) * r = u
    generalize (n + 1) * (a + b) = v
    omega

/-- Theorem 2, including both resource bounds when the initial messages are empty. -/
theorem linearCostDisclosure : LinearCostDisclosure := linearCost_of_exact exactFromConstantError

/-- Corollary 3 of the paper, with an explicit polynomial. -/
theorem perfectDisclosure : PerfectDisclosure := by
  intro n hn f
  obtain ⟨R, A, B, _, _, p, r, a, b, herr, hbits, hab, hr⟩ := approximateDisclosure n hn f
  obtain ⟨R', A', B', p', r', a', b', hperf, hbits', hab', hr'⟩ :=
    exactFromConstantError n f R A B p r a b hbits herr
  have h1 : n + 1 ≤ 2 * n := by omega
  refine ⟨R', A', B', p', r', a', b', hperf, hbits', hab'.trans ?_, hr'.trans ?_⟩
  · have hn24 : 1 ≤ n ^ 24 := Nat.one_le_pow _ _ hn
    calc 600 * (n + 1) * (a + b) + 1 ≤ 600 * (2 * n) * (2 ^ 54 * n ^ 23) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hab) _
      _ = 1200 * 2 ^ 54 * n ^ 24 + 1 := by ring
      _ ≤ 1200 * 2 ^ 54 * n ^ 24 + n ^ 24 := by omega
      _ = (1200 * 2 ^ 54 + 1) * n ^ 24 := by ring
      _ ≤ 2 ^ 66 * n ^ 24 := Nat.mul_le_mul_right _ (by norm_num)
  · have hn23 : 1 ≤ n ^ 23 := Nat.one_le_pow _ _ hn
    calc 400 * (n + 1) * (r + a + b + 1)
        ≤ 400 * (2 * n) * (2 ^ 54 * n ^ 23 + 2 ^ 54 * n ^ 23 + n ^ 23) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)
      _ = 800 * (2 ^ 55 + 1) * n ^ 24 := by ring
      _ ≤ 2 ^ 66 * n ^ 24 := Nat.mul_le_mul_right _ (by norm_num)

end CDS

namespace CDS.Quantum.Pad

/-- Corollary 4, quantum disclosure with Alice's private Pauli key. -/
theorem polynomialHybridDisclosure : PolynomialHybridDisclosure := by
  classical
  intro n hn f
  obtain ⟨R,A,B,c,r,a,b,hc,hbits,hcom,hrand⟩ := CDS.perfectDisclosure n hn f
  obtain ⟨fr,fa,fb,cardR,cardA,cardB⟩ := hbits
  let : Fintype R := Fintype.ofFinite R
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  have : Nonempty R := (Nat.card_pos_iff.mp (by rw [cardR]; positivity)).1
  refine ⟨R × R, A × A, B × B, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hybrid c, r+r, a+a, b+b, hybrid_perfect c hc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_prod, cardR, pow_add]
  · rw [Nat.card_prod, pow_add]
    exact Nat.mul_le_mul cardA cardA
  · rw [Nat.card_prod, pow_add]
    exact Nat.mul_le_mul cardB cardB
  · omega
  · omega

/-- The balanced-input perfect classical CDS corollary yields a perfect
qubit protocol with polynomial *total* cost and a separable shared state. -/
theorem polynomial {n : ℕ} (hn : 1 ≤ n) (f : Input n → Input n → Bool) :
    ∃ q : Quantum.Protocol n, q.Perfect f ∧ q.cost ≤ 2^69*n^24 := by
  obtain ⟨R,A,B,c,r,a,b,hc,hbits,hcom,hfair⟩ := CDS.perfectDisclosure n hn f
  obtain ⟨q,hq,_,_,_,_,hqcost⟩ := of_classical c hc hbits
  refine ⟨q,hq,?_⟩
  rw [hqcost]
  have hpow : 1 ≤ n^24 := Nat.one_le_pow _ _ hn
  omega

end CDS.Quantum.Pad

namespace CDS.Quantum

/-- Corollary 4. Quantum disclosure with one encrypted qubit and classical messages,
perfect routing, and perfect distributed measurement all have polynomial cost. -/
theorem polynomialDisclosureAndRouting : PolynomialDisclosureAndRouting := by
  have routing := Routing.polynomial (fun _ hn f => Pad.polynomial hn f)
  exact ⟨Pad.polynomialHybridDisclosure, routing, Measure.polynomial routing⟩

/-- Proposition 5, for simultaneous one-qubit CDQS with arbitrary mixed resources. -/
theorem exactFromConstantError : ExactFromConstantError := Reduction.proposition_five

end CDS.Quantum
