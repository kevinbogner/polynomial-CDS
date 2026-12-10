module

public import CDS.Fibers

@[expose] public section

/-! Nested binary linear codes for disclosing a bit. Counting matrices gives
a dimension-`k` subcode with both primal and dual distance above a tenth of
the length. The translates of the Hamming ball around its words leave a
shift uncovered. Adding this shift gives a dimension-`k+1` code with the
same distance guarantee. A uniform tape selects a uniform word in the coset
of the secret bit. -/
noncomputable section

namespace CDS
open scoped BigOperators Classical
open Finset

/-- A code of length `l` with `k` uniform bits. -/
structure GoodCode (l k : ℕ) where
  enc : Bit → (Fin k → Bit) → (Fin l → Bit)
  far : ∀ u u', l ≤ 10 * hammingDist (enc 0 u) (enc 1 u')
  hidden : ∀ S : Finset (Fin l), 10 * S.card ≤ l →
    ∃ φ : (Fin k → Bit) ≃ (Fin k → Bit), ∀ u, ∀ i ∈ S, enc 1 (φ u) i = enc 0 u i

namespace Code

/-- The words of length `l` with at most `t` ones. -/
def light (l t : ℕ) : Finset (Fin l → Bit) := univ.filter fun c => hammingNorm c ≤ t

theorem zeros_add_norm {l : ℕ} (c : Fin l → Bit) :
    (univ.filter fun i => c i = 0).card + hammingNorm c = l := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin l)))
    (fun i => c i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- The weight of a word: `9` to the number of its zeros. -/
def weight {l : ℕ} (c : Fin l → Bit) : ℕ := ∏ i, if c i = 0 then 9 else 1

theorem sum_weight (l : ℕ) : ∑ c : Fin l → Bit, weight c = 10 ^ l := by
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : Fin l) (b : Bit) => (if b = 0 then 9 else 1 : ℕ))]
  have h2 : ∑ b : Bit, (if b = 0 then 9 else 1 : ℕ) = 10 := by decide
  simp [h2]

theorem weight_eq {l : ℕ} (c : Fin l → Bit) :
    weight c = 9 ^ (univ.filter fun i => c i = 0).card := by
  unfold weight
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The volume bound: the weights of all words add up to `10 ^ l`, and a word
with at most `t` ones has weight at least `9 ^ (l - t)`. -/
theorem card_light_mul {l t : ℕ} : (light l t).card * 9 ^ (l - t) ≤ 10 ^ l := by
  calc (light l t).card * 9 ^ (l - t) = ∑ _c ∈ light l t, 9 ^ (l - t) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ c ∈ light l t, weight c := by
        apply Finset.sum_le_sum
        intro c hc
        rw [weight_eq]
        apply Nat.pow_le_pow_right (by norm_num)
        have hz := zeros_add_norm c
        have hn : hammingNorm c ≤ t := (Finset.mem_filter.mp hc).2
        omega
    _ ≤ ∑ c : Fin l → Bit, weight c := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 10 ^ l := sum_weight l

private theorem pow_split {x y s : ℕ} (hb : x ≤ y) (h4 : 2 * x ^ 4 ≤ y ^ 4) :
    2 * (x ^ s * x ^ 4) ≤ y ^ s * y ^ 4 := by
  have hs : x ^ s ≤ y ^ s := Nat.pow_le_pow_left hb s
  calc 2 * (x ^ s * x ^ 4) = x ^ s * (2 * x ^ 4) := by ring
    _ ≤ y ^ s * y ^ 4 := Nat.mul_le_mul hs h4

/-- For `t ≥ 4`, twice the number of words of length `10 t` with at most `t`
ones is at most `2 ^ (5 t)`. -/
theorem two_mul_card_light {t : ℕ} (ht : 4 ≤ t) :
    2 * (light (10 * t) t).card ≤ 2 ^ (5 * t) := by
  have h := card_light_mul (l := 10 * t) (t := t)
  have h9 : 10 * t - t = 9 * t := by omega
  rw [h9] at h
  have hnum : 2 * 10 ^ (10 * t) ≤ 2 ^ (5 * t) * 9 ^ (9 * t) := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 4 := ⟨t - 4, by omega⟩
    have e1 : 10 ^ (10 * (s + 4)) = (10 ^ 10) ^ s * (10 ^ 10) ^ 4 := by
      rw [← pow_add, ← pow_mul]
    have e2 : 2 ^ (5 * (s + 4)) * 9 ^ (9 * (s + 4)) =
        (2 ^ 5 * 9 ^ 9) ^ s * (2 ^ 5 * 9 ^ 9) ^ 4 := by
      rw [← pow_add, mul_pow, ← pow_mul, ← pow_mul]
    rw [e1, e2]
    exact pow_split (by norm_num) (by norm_num)
  have hpos : 0 < 9 ^ (9 * t) := by positivity
  have hmul : 2 * (light (10 * t) t).card * 9 ^ (9 * t) ≤ 2 ^ (5 * t) * 9 ^ (9 * t) := by
    calc 2 * (light (10 * t) t).card * 9 ^ (9 * t)
        = 2 * ((light (10 * t) t).card * 9 ^ (9 * t)) := by ring
      _ ≤ 2 * 10 ^ (10 * t) := Nat.mul_le_mul_left 2 h
      _ ≤ _ := hnum
  exact Nat.le_of_mul_le_mul_right hmul hpos

abbrev Mat (l k : ℕ) := Matrix (Fin l) (Fin k) Bit

/-- For a fixed nonzero row combination every output has the same number
of preimages among the matrices. -/
private theorem count_vecMul_eq {l k : ℕ} (a : Word l) (ha : a ≠ 0) (b : Word k) :
    count (fun G : Mat l k => Matrix.vecMul a G) b =
      count (fun G : Mat l k => Matrix.vecMul a G) 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  have key : ∀ x : Bit, x ≠ 0 → x = 1 := by decide
  have hi1 : a i₀ = 1 := key _ hi₀
  let E (b : Fin k → Bit) : Mat l k := Matrix.of fun i j => if i = i₀ then b j else 0
  have hE (b : Fin k → Bit) : Matrix.vecMul a (E b) = b := by
    funext j
    change ∑ i, a i * (if i = i₀ then b j else 0) = b j
    rw [Finset.sum_eq_single i₀]
    · simp [hi1]
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  symm
  apply Nat.card_congr
  refine (Equiv.addRight (E b)).subtypeEquiv fun G => ?_
  change Matrix.vecMul a G = 0 ↔ Matrix.vecMul a (G + E b) = b
  rw [Matrix.vecMul_add, hE]
  exact ⟨fun h => by rw [h,zero_add], fun h => add_right_cancel (h.trans (zero_add b).symm)⟩

/-- A nonzero combination of the rows vanishes for one matrix in `2 ^ k`. -/
theorem card_vecMul_zero {l k : ℕ} (a : Fin l → Bit) (ha : a ≠ 0) :
    count (fun G : Mat l k => Matrix.vecMul a G) 0 * 2 ^ k = Nat.card (Mat l k) := by
  have htot := total_count (fun G : Mat l k => Matrix.vecMul a G)
  rw [← htot, Finset.sum_congr rfl (fun b _ => count_vecMul_eq a ha b), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_comm]

/-- The matrix and the shift give a code with the two properties. -/
def Good (t : ℕ) (ω : Mat (10 * t) (5 * t) × (Fin (10 * t) → Bit)) : Prop :=
  (∀ w : Fin (5 * t) → Bit, t < hammingNorm (ω.1.mulVec w + ω.2)) ∧
  (∀ a : Fin (10 * t) → Bit, a ≠ 0 → hammingNorm a ≤ t → Matrix.vecMul a ω.1 ≠ 0)

private theorem word_card (l : ℕ) : Fintype.card (Word l) = 2^l := by
  simp [Word, ZMod.card]

private theorem fiber_card {Ω W : Type} [Fintype Ω] [DecidableEq W] (F : Ω → W) (w : W) :
    (univ.filter fun q => F q = w).card = count F w := by
  simp [count, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Count a union of events after expressing all sizes over one denominator. -/
private theorem union_bound {Ω I : Type} [DecidableEq Ω] (s : Finset I)
    (event : I → Finset Ω) (D b : ℕ) (h : ∀ i ∈ s, (event i).card * D ≤ b) :
    (s.biUnion event).card * D ≤ s.card * b := by
  calc _ ≤ (∑ i ∈ s, (event i).card) * D := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ i ∈ s, (event i).card * D := Finset.sum_mul _ _ _
    _ ≤ ∑ _i ∈ s, b := Finset.sum_le_sum h
    _ = _ := by simp

/-- Select a generator whose nonzero words and nonzero dual words all have
weight greater than `t`. A fixed nonzero input gives a uniform output.
A fixed nonzero dual word vanishes on the columns with probability `2^(-5t)`. -/
private theorem exists_generator {t : ℕ} (ht : 4 ≤ t) :
    ∃ G : Mat (10*t) (5*t),
      (∀ u : Word (5*t), u ≠ 0 → t < hammingNorm (G.mulVec u)) ∧
      (∀ a : Word (10*t), a ≠ 0 → hammingNorm a ≤ t → Matrix.vecMul a G ≠ 0) := by
  let l := 10*t
  let k := 5*t
  let P := 2^k
  let M := Fintype.card (Mat l k)
  let V := (light l t).card
  have PP : 2^l = P*P := by dsimp [l,P,k]; rw [← pow_add]; congr 1; omega
  have hP : 0 < P := by dsimp [P]; positivity
  have hM : 0 < M := Fintype.card_pos
  have hV : 0 < V := Finset.card_pos.mpr ⟨0, by simp [light]⟩
  have vol : 2*V ≤ P := two_mul_card_light ht
  let seeds := (univ : Finset (Word k)).erase 0
  let lowDual := (light l t).erase 0
  let primal (z : Word k × Word l) := univ.filter (fun G : Mat l k => G.mulVec z.1 = z.2)
  let dual (a : Word l) := univ.filter (fun G : Mat l k => Matrix.vecMul a G = 0)
  have first : ((seeds ×ˢ light l t).biUnion primal).card * (P*P) ≤ (P*V)*M := by
    refine (union_bound _ _ _ M ?_).trans ?_
    · rintro ⟨u,w⟩ hz
      have hu := Finset.ne_of_mem_erase (Finset.mem_product.mp hz).1
      let e := (Matrix.transposeAddEquiv (Fin l) (Fin k) Bit).toEquiv
      have h := count_reindex e (fun G : Mat k l => Matrix.vecMul u G) w
      change count (fun G : Mat l k => Matrix.vecMul u G.transpose) w = _ at h
      simp only [Matrix.vecMul_transpose] at h
      dsimp only [primal]
      rw [← PP, fiber_card (fun G : Mat l k => G.mulVec u) w, h, count_vecMul_eq u hu w, card_vecMul_zero u hu]
      exact (Nat.card_congr e.symm).le.trans_eq (Nat.card_eq_fintype_card)
    · apply Nat.mul_le_mul_right
      rw [Finset.card_product]
      exact Nat.mul_le_mul_right V (by simp [seeds, P])
  have second : (lowDual.biUnion dual).card * (P*P) ≤ (V-1)*(M*P) := by
    refine (union_bound _ _ _ (M*P) ?_).trans_eq ?_
    · intro a ha
      dsimp only [dual]
      rw [fiber_card (fun G : Mat l k => Matrix.vecMul a G) 0, ← Nat.mul_assoc, card_vecMul_zero a (Finset.ne_of_mem_erase ha),
        Nat.card_eq_fintype_card]
    · dsimp only [lowDual]
      rw [Finset.card_erase_of_mem (by simp [light])]
  have hcounts : P*V + (V-1)*P < P*P := by
    rw [mul_comm P V, ← Nat.add_mul]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hP
  let bad := (seeds ×ˢ light l t).biUnion primal ∪ lowDual.biUnion dual
  have hbad : bad.card < (univ : Finset (Mat l k)).card := by
    change bad.card < M
    apply Nat.lt_of_mul_lt_mul_right (a := P*P)
    calc bad.card*(P*P) ≤ (_+_)*(P*P) := Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
      _ ≤ P*V*M + (V-1)*(M*P) := by rw [Nat.add_mul]; exact Nat.add_le_add first second
      _ = (P*V + (V-1)*P)*M := by ring
      _ < M*(P*P) := by rw [mul_comm M]; exact Nat.mul_lt_mul_of_pos_right hcounts hM
  obtain ⟨G, _, hG⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  refine ⟨G, ?_, ?_⟩
  · intro u hu
    by_contra! h
    apply hG
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨(u,G.mulVec u), by simp [seeds,hu,light,h], by simp [primal]⟩)
  · intro a ha hw he
    apply hG
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨a, by simp [lowDual,ha,light,hw], by simp [dual,he]⟩)

/-- After the generator is fixed, fewer than all shifts are a light word
minus a generated word. Every word in the chosen coset has weight above `t`. -/
private theorem exists_shift {t : ℕ} (ht : 4 ≤ t) (G : Mat (10*t) (5*t)) :
    ∃ v : Word (10*t), ∀ u : Word (5*t), t < hammingNorm (G.mulVec u + v) := by
  let s := (univ : Finset (Word (5*t))) ×ˢ light (10*t) t
  let bad := s.image (fun z => z.2 - G.mulVec z.1)
  have hV := two_mul_card_light ht
  have hVpos : 0 < (light (10*t) t).card := card_pos.mpr ⟨0, by simp [light]⟩
  have hbad : bad.card < (univ : Finset (Word (10*t))).card := by
    refine lt_of_le_of_lt (Finset.card_image_le) ?_
    dsimp only [s]
    rw [card_product, card_univ, card_univ, word_card, word_card]
    have hsplit : 2^(10*t) = 2^(5*t)*2^(5*t) := by rw [←pow_add]; congr 1; omega
    rw [hsplit]
    apply Nat.mul_lt_mul_of_pos_left <;> first | positivity | omega
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  refine ⟨v,fun u => ?_⟩
  by_contra! h
  apply hv
  exact mem_image.mpr ⟨(u,G.mulVec u+v), by simp [s,light,h], by simp⟩

theorem exists_good {t : ℕ} (ht : 4 ≤ t) : ∃ ω, Good t ω := by
  obtain ⟨G,_,hd⟩ := exists_generator ht
  obtain ⟨v,hv⟩ := exists_shift ht G
  exact ⟨(G,v),hv,hd⟩

private theorem project_surjective {t : ℕ} (G : Mat (10*t) (5*t))
    (hdual : ∀ a : Word (10*t), a ≠ 0 → hammingNorm a ≤ t → Matrix.vecMul a G ≠ 0)
    (S : Finset (Fin (10*t))) (hSt : S.card ≤ t) :
    Function.Surjective (fun (u : Word (5*t)) (i : S) => G.mulVec u i) := by
  let A : Matrix S (Fin (5 * t)) Bit := G.submatrix (fun i : S => (i : Fin (10 * t))) id
  have hinj : Function.Injective A.vecMul := by
    intro c c' hcc
    by_contra hne
    have hd0 : c - c' ≠ 0 := fun h => hne (sub_eq_zero.mp h)
    have hcc' : Matrix.vecMul c A = Matrix.vecMul c' A := hcc
    have hdA : Matrix.vecMul (c - c') A = 0 := by
      rw [Matrix.sub_vecMul, hcc', sub_self]
    let a : Fin (10 * t) → Bit := fun i => if h : i ∈ S then (c - c') ⟨i, h⟩ else 0
    have ha0 : a ≠ 0 := by
      intro h
      apply hd0
      funext i
      have := congrFun h i.1
      simpa [a, i.2] using this
    have hnorm : hammingNorm a ≤ t := by
      refine le_trans ?_ hSt
      unfold hammingNorm
      apply Finset.card_le_card
      intro i hi
      by_contra hiS
      simp [a, hiS] at hi
    have haG : Matrix.vecMul a G = 0 := by
      funext j
      have hj : ∑ i : S, (c - c') i * A i j = 0 := congrFun hdA j
      change ∑ i, a i * G i j = 0
      calc ∑ i, a i * G i j = ∑ i ∈ S, a i * G i j :=
            (Finset.sum_subset (Finset.subset_univ S) (f := fun i => a i * G i j)
              (fun i _ hi => by simp [a, hi])).symm
        _ = ∑ i : S, a i * G i j := (Finset.sum_coe_sort S (fun i => a i * G i j)).symm
        _ = ∑ i : S, (c - c') i * A i j := by
            apply Finset.sum_congr rfl
            intro i _
            simp [a, A, i.2]
        _ = 0 := hj
    exact hdual a ha0 hnorm haG
  have hsurj : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr
      (Matrix.vecMul_injective_iff.mp hinj).rank_matrix
  exact hsurj

private def cosetCode {t : ℕ} (G : Mat (10*t) (5*t)) (v : Word (10*t))
    (h : Good t (G,v)) : GoodCode (10*t) (5*t) := by
  obtain ⟨hfar,hdual⟩ := h
  refine { enc := fun s u i => G.mulVec u i + s * v i, far := ?_, hidden := ?_ }
  · intro u u'
    have h := hfar (u + u')
    have hd : hammingDist (fun i => G.mulVec u i + 0 * v i) (fun i => G.mulVec u' i + 1 * v i) =
        hammingNorm (G.mulVec (u + u') + v) := by
      rw [hammingDist_eq_hammingNorm]
      congr 1
      funext i
      change -(G.mulVec u i + 0 * v i) + (G.mulVec u' i + 1 * v i) = (G.mulVec (u + u') + v) i
      rw [Matrix.mulVec_add, CharTwo.neg_eq]
      simp only [Pi.add_apply]
      ring
    rw [hd]
    change t < hammingNorm (G.mulVec (u + u') + v) at h
    omega
  · intro S hS
    have hSt : S.card ≤ t := by omega
    have hsurj := project_surjective G hdual S hSt
    obtain ⟨uS, huS⟩ := hsurj (fun i : S => v i)
    refine ⟨Equiv.addRight uS, fun u i hi => ?_⟩
    have hi' : G.mulVec uS i = v i := congrFun huS ⟨i, hi⟩
    change G.mulVec (u + uS) i + 1 * v i = G.mulVec u i + 0 * v i
    rw [Matrix.mulVec_add, Pi.add_apply, hi', one_mul, zero_mul, add_zero, add_assoc,
      CharTwo.add_self_eq_zero, add_zero]

/-- A binary linear code and its codimension-one subcode. The encoder
parametrizes each coset injectively, hence a uniform tape samples it uniformly. -/
structure NestedCode (l k : ℕ) extends GoodCode l k where
  base : Submodule Bit (Word l)
  full : Submodule Bit (Word l)
  nested : base ≤ full
  dim_base : Module.finrank Bit base = k
  dim_full : Module.finrank Bit full = k+1
  base_words : ∀ w, w ∈ base ↔ ∃ u, enc 0 u = w
  full_words : ∀ w, w ∈ full ↔ ∃ s u, enc s u = w
  cosets : ∀ s u, enc s u = enc 0 u + s • enc 1 0
  injective : Function.Injective (fun z : Bit × Word k => enc z.1 z.2)
  uniform_projection : ∀ s (S : Finset (Fin l)), 10*S.card ≤ l → ∀ z : S → Bit,
    count (fun u (i : S) => enc s u i) z * 2^S.card = 2^k
  distance : ∀ w ∈ full, w ≠ 0 → l < 10*hammingNorm w
  dual_distance : ∀ a : Word l, a ≠ 0 → (∀ w ∈ base, dotProduct a w = 0) →
    l < 10*hammingNorm a

/-- For every `t ≥ 4`, the paper's nested codes have dimensions `5t` and
`5t+1` and both stated minimum distances strictly exceed `t`. -/
theorem exists_nested {t : ℕ} (ht : 4 ≤ t) : Nonempty (NestedCode (10*t) (5*t)) := by
  obtain ⟨G,hG,hd⟩ := exists_generator ht
  obtain ⟨v,hv⟩ := exists_shift ht G
  let L : (Bit × Word (5*t)) →ₗ[Bit] Word (10*t) :=
    { toFun := fun z => G.mulVec z.2 + z.1 • v
      map_add' := fun x y => by simp [Matrix.mulVec_add,add_smul]; abel
      map_smul' := fun a x => by simp [Matrix.mulVec_smul, smul_add, smul_smul] }
  have inj : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    rintro ⟨s,u⟩ e
    change G.mulVec u + s • v = 0 at e
    rcases bit_cases s with rfl | rfl
    · simp only [zero_smul,add_zero] at e
      have hu : u = 0 := by
        by_contra h
        have := hG u h
        simp [e] at this
      simp [hu]
    · simp only [one_smul] at e
      have := hv u
      simp [e] at this))
  have baseInj : Function.Injective G.mulVecLin := by
    intro u u' he
    have hh : L (0,u) = L (0,u') := by simpa [L] using he
    exact congrArg Prod.snd (inj hh)
  let code := cosetCode G v ⟨hv,hd⟩
  have enc (s : Bit) (u : Word (5*t)) : code.enc s u = L (s,u) := rfl
  refine ⟨{
    toGoodCode := code
    base := G.mulVecLin.range
    full := L.range
    nested := ?_
    dim_base := ?_
    dim_full := ?_
    base_words := ?_
    full_words := ?_
    cosets := ?_
    injective := inj
    uniform_projection := ?_
    distance := ?_
    dual_distance := ?_ }⟩
  · rintro w ⟨u,rfl⟩
    exact ⟨(0,u), by simp [L]⟩
  · rw [LinearMap.finrank_range_of_inj baseInj]
    simp
  · rw [LinearMap.finrank_range_of_inj inj, Module.finrank_prod]
    simp [add_comm]
  · intro w
    simp [LinearMap.mem_range,enc,L]
  · intro w
    simp [LinearMap.mem_range,enc,Prod.exists]
  · intro s u
    simp [enc,L]
  · intro s S small z
    let proj (u : Word (5*t)) (i : S) := code.enc s u i
    have same (w : S → Bit) : count proj w = count proj z := by
      obtain ⟨d,hd'⟩ := project_surjective G hd S (by omega) (z-w)
      have shift (u : Word (5*t)) : proj (u+d) = proj u + (z-w) := by
        funext i
        change G.mulVec (u+d) i + s*v i = (G.mulVec u i + s*v i) + (z-w) i
        rw [Matrix.mulVec_add, Pi.add_apply, ← congrFun hd' i]
        abel
      apply Nat.card_congr
      refine (Equiv.addRight d).subtypeEquiv fun u => ?_
      change proj u = w ↔ proj (u+d) = z
      rw [shift]
      constructor
      · intro h
        rw [h]; abel
      · intro h
        apply add_right_cancel (b := z-w)
        rw [h]; abel
    have all := total_count proj
    rw [Finset.sum_congr rfl (fun w _ => same w), Finset.sum_const, card_univ,
      smul_eq_mul, Fintype.card_fun, ZMod.card, Fintype.card_coe,
      Nat.card_eq_fintype_card, word_card, mul_comm] at all
    exact all
  · rintro w ⟨⟨s,u⟩,rfl⟩ hn
    change G.mulVec u + s • v ≠ 0 at hn
    change 10*t < 10 * hammingNorm (G.mulVec u + s • v)
    rcases bit_cases s with rfl | rfl
    · simp only [zero_smul,add_zero] at hn ⊢
      have hu : u ≠ 0 := by rintro rfl; simp at hn
      have := hG u hu
      omega
    · simp only [one_smul]
      have := hv u
      omega
  · intro a ha orth
    have az : Matrix.vecMul a G = 0 := by
      funext j
      have hh := orth (G.mulVec (Pi.single j 1)) ⟨Pi.single j 1,rfl⟩
      simpa only [Matrix.dotProduct_mulVec,dotProduct_single,mul_one,Pi.zero_apply] using hh
    by_contra! hle
    exact hd a ha (by omega) az

/-- The code used by both amplifiers is the coset encoder of the nested pair. -/
theorem exists_code {t : ℕ} (ht : 4 ≤ t) : Nonempty (GoodCode (10*t) (5*t)) := by
  obtain ⟨c⟩ := exists_nested ht
  exact ⟨c.toGoodCode⟩

end Code
end CDS
