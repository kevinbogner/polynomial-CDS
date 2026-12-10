module

public import CDS.QuantumBasis
public import CDS.QuantumPadRegister

@[expose] public section

/-! Local implementation of independent repetitions with a uniformly chosen
codeword. A register of repeated basis labels is represented by a word. -/

namespace CDS.Quantum.Parallel

open Matrix Finset
open scoped BigOperators ComplexOrder Kronecker Classical

noncomputable section

/-- Finite Kronecker product in a basis directly indexed by words. -/
def product {I O : Type} {l : ℕ} (K : Fin l → Matrix O I ℂ) :
    Matrix (Fin l → O) (Fin l → I) ℂ := fun a b => ∏ i, K i (a i) (b i)

theorem product_adj {I O : Type} {l : ℕ} (K : Fin l → Matrix O I ℂ) :
    (product K)ᴴ = product (fun i => (K i)ᴴ) := by
  ext i j
  simp [product,Matrix.conjTranspose_apply]

theorem product_mul {I M O : Type} [Fintype M] {l : ℕ}
    (A : Fin l → Matrix O M ℂ) (B : Fin l → Matrix M I ℂ) :
    product A * product B = product (fun i => A i * B i) := by
  ext i j
  simp only [Matrix.mul_apply, product, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun k a => A k (i k) a * B k a (j k))).symm

theorem product_sum {I O K : Type} [Fintype K] {l : ℕ} (A : Fin l → K → Matrix O I ℂ) :
    (∑ k : Fin l → K, product (fun i => A i (k i))) = product (fun i => ∑ j, A i j) := by
  ext a b
  simp only [Matrix.sum_apply, product]
  exact (Fintype.prod_sum (fun i t => A i t (a i) (b i))).symm

theorem product_one {I : Type} [DecidableEq I] (l : ℕ) :
    product (fun _ : Fin l => (1 : Operator I)) = 1 := by
  ext a b
  by_cases hab : a=b
  · subst b
    simp [product]
  · have h : ∃ i, a i ≠ b i := by
      by_contra hn
      push Not at hn
      exact hab (funext hn)
    obtain ⟨i,hi⟩ := h
    rw [Matrix.one_apply_ne hab]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem product_complete {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [Fintype K]
    {l : ℕ} (A : Fin l → K → Matrix O I ℂ)
    (h : ∀ i, ∑ k, (A i k)ᴴ * A i k = 1) :
    ∑ k : Fin l → K, (product (fun i => A i (k i)))ᴴ * product (fun i => A i (k i)) = 1 := by
  simp_rw [product_adj, product_mul]
  rw [product_sum (fun i k => (A i k)ᴴ * A i k)]
  simp only [h,product_one]

/-- Arrange two words register-by-register. -/
def zip {A B : Type} (l : ℕ) : ((Fin l → A) × (Fin l → B)) ≃ (Fin l → A × B) where
  toFun p i := (p.1 i,p.2 i)
  invFun v := (Prod.fst ∘ v,Prod.snd ∘ v)
  left_inv _ := rfl
  right_inv _ := rfl

theorem product_kron {I J O P : Type} {l : ℕ} (A : Fin l → Matrix O I ℂ) (B : Fin l → Matrix P J ℂ) :
    product A ⊗ₖ product B = (product (fun i => A i ⊗ₖ B i)).submatrix (zip l) (zip l) := by
  ext ⟨a,b⟩ ⟨r,s⟩
  exact (Finset.prod_mul_distrib).symm

def fromWord {I : Type} : (m : ℕ) → (Fin m → I) → Coset.TensorIdx I m
  | 0, _ => ()
  | m+1, w => (w 0, fromWord m (w ∘ Fin.succ))

theorem fromWord_left {I : Type} : ∀ m (v : Coset.TensorIdx I m), fromWord m (Coset.tensorWord m v) = v
  | 0, () => rfl
  | m+1, ⟨v,t⟩ => congrArg (v,·) (fromWord_left m t)

theorem fromWord_right {I : Type} : ∀ m (v : Fin m → I), Coset.tensorWord m (fromWord m v) = v
  | 0, _ => funext (fun i => Fin.elim0 i)
  | m+1, v => funext (Fin.cases rfl fun i => congrFun (fromWord_right m (v ∘ Fin.succ)) i)

/-- Relate the word basis to the iterated product basis used for the trace
norm and the coset decoder. -/
def wordEquiv (I : Type) (l : ℕ) : Coset.TensorIdx I l ≃ (Fin l → I) :=
  ⟨Coset.tensorWord l, fromWord l, fromWord_left l, fromWord_right l⟩

theorem tensor_reindex {I : Type} {l : ℕ} (M : Fin l → Operator I) :
    (product M).submatrix (wordEquiv I l) (wordEquiv I l) = Coset.tensorMatrix l M := by
  ext i j
  exact (Coset.tensorMatrix_entry l M i j).symm

/-- The basis isometry that supplies one secret basis state to Alice. -/
def insertBasis {A : Type} [DecidableEq A] (s : Bit) : Matrix (Qubit × A) A ℂ :=
  fun i j => if i = (Basis.qb s,j) then 1 else 0

theorem insertBasis_complete {A : Type} [Fintype A] [DecidableEq A] (s : Bit) :
    (insertBasis (A:=A) s)ᴴ * insertBasis (A:=A) s = 1 := by
  ext i j
  simp [insertBasis,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.one_apply,apply_ite,eq_comm]

/-- A single-copy Alice encoder with its bit fixed. -/
def aliceKraus {A O : Type} [Fintype A] [DecidableEq A] [Fintype O]
    (C : Channel (Qubit × A) O) (s : Bit) (k : Fin C.krausCount) : Matrix O A ℂ :=
  C.kraus k * insertBasis (A:=A) s

theorem alice_complete {A O : Type} [Fintype A] [DecidableEq A] [Fintype O]
    (C : Channel (Qubit × A) O) (s : Bit) :
    ∑ k, (aliceKraus C s k)ᴴ * aliceKraus C s k = 1 := by
  have he (k : Fin C.krausCount) : (aliceKraus C s k)ᴴ * aliceKraus C s k =
      (insertBasis (A:=A) s)ᴴ * ((C.kraus k)ᴴ * C.kraus k) * insertBasis (A:=A) s := by
    unfold aliceKraus
    rw [Matrix.conjTranspose_mul (C.kraus k) (insertBasis (A:=A) s)]
    simp only [Matrix.mul_assoc]
  simp_rw [he]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, C.complete, Matrix.mul_one, insertBasis_complete]

/-- Join two Kraus families against a shared input matrix. -/
def joint {I J O P A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    (K : A → Matrix O I ℂ) (L : B → Matrix P J ℂ) (σ : Operator (I × J)) : Operator (O × P) :=
  ∑ a, ∑ b, (K a ⊗ₖ L b) * σ * (K a ⊗ₖ L b)ᴴ

theorem ofKraus_joint {I J O P A B : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype A] [Fintype B] [Fintype O] [Fintype P]
    (K : A → Matrix O I ℂ) (L : B → Matrix P J ℂ) (hK hL) (σ : Operator (I × J)) :
    (Pad.ofKraus K hK).both (Pad.ofKraus L hL) σ = joint K L σ := by
  unfold Channel.both Pad.ofKraus joint
  rw [(Fintype.equivFin A).symm.sum_comp (fun a =>
    ∑ j : Fin (Fintype.card B), (K a ⊗ₖ L ((Fintype.equivFin B).symm j)) * σ *
      (K a ⊗ₖ L ((Fintype.equivFin B).symm j))ᴴ)]
  exact Finset.sum_congr rfl fun a _ => (Fintype.equivFin B).symm.sum_comp (fun b => (K a ⊗ₖ L b) * σ * (K a ⊗ₖ L b)ᴴ)

theorem joint_product {I J O P A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    {l : ℕ} (K : Fin l → A → Matrix O I ℂ) (L : Fin l → B → Matrix P J ℂ)
    (σ : Fin l → Operator (I × J)) :
    joint (fun a : Fin l → A => product (fun i => K i (a i)))
      (fun b : Fin l → B => product (fun i => L i (b i))) ((product σ).submatrix (zip l) (zip l)) =
    (product (fun i => joint (K i) (L i) (σ i))).submatrix (zip l) (zip l) := by
  let V i a b := K i a ⊗ₖ L i b
  let H i a b := V i a b * σ i * (V i a b)ᴴ
  have he (a : Fin l → A) (b : Fin l → B) :
      (product (fun i => K i (a i)) ⊗ₖ product (fun i => L i (b i))) *
      ((product σ).submatrix (zip l) (zip l)) *
      (product (fun i => K i (a i)) ⊗ₖ product (fun i => L i (b i)))ᴴ =
      (product (fun i => H i (a i) (b i))).submatrix (zip l) (zip l) := by
    rw [product_kron, Matrix.conjTranspose_submatrix]
    simp only [Matrix.submatrix_mul_equiv, product_adj, product_mul, V, H]
  unfold joint
  simp_rw [he]
  have hs {W Y Z D : Type} [Fintype D] (F : D → Matrix W Y ℂ) (e : Z → W) {Z' : Type} (e' : Z' → Y) :
      ∑ d, (F d).submatrix e e' = (∑ d, F d).submatrix e e' := by
    ext i j; simp only [Matrix.sum_apply, Matrix.submatrix_apply]
  simp_rw [hs]
  congr 1
  calc (∑ a : Fin l → A, ∑ b : Fin l → B, product fun i => H i (a i) (b i)) =
      ∑ a : Fin l → A, product (fun i => ∑ b : B, H i (a i) b) :=
        Finset.sum_congr rfl fun a _ => product_sum (fun i b => H i (a i) b)
    _ = _ := product_sum (fun i a => ∑ b, H i a b)

/-- A finite family mixed with locally generated uniform coins. -/
def amplitude (U : Type) [Fintype U] : ℂ := ((Real.sqrt (Fintype.card U : ℝ))⁻¹ : ℝ)

theorem amp_sq (U : Type) [Fintype U] :
    star (amplitude U) * amplitude U = (Fintype.card U : ℂ)⁻¹ := by
  let x : ℝ := (Real.sqrt (Fintype.card U : ℝ))⁻¹
  change star (x : ℂ) * (x : ℂ) = _
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  change (( (Real.sqrt (Fintype.card U : ℝ))⁻¹ * (Real.sqrt (Fintype.card U : ℝ))⁻¹ : ℝ) : ℂ) = _
  rw [← mul_inv, ← sq, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]

theorem uniform_complete {I O U K : Type} [Fintype I] [DecidableEq I] [Fintype O] [Fintype U] [Nonempty U]
    [Fintype K] (A : U → K → Matrix O I ℂ) (h : ∀ u, ∑ k, (A u k)ᴴ * A u k = 1) :
    ∑ t : U × K, (amplitude U • A t.1 t.2)ᴴ * (amplitude U • A t.1 t.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Finset.smul_sum, h, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm (amplitude U) (star _), amp_sq, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]
  simp

/-- Alice privately draws the uniform coset representative and encodes each
of its bits through a fixed copy of her channel. Bob runs independent copies
of his channel. -/
def alice {n l k : ℕ} (p : Protocol n) (x : Input n) (c : GoodCode l k) (s : Bit) :
    Channel (Fin l → Register p.aliceShare) (Fin l → Register p.aliceMessage) :=
  let K (u : Fin k → Bit) (a : Fin l → Fin (p.alice x).krausCount) :=
    product (fun i => aliceKraus (p.alice x) (c.enc s u i) (a i))
  Pad.ofKraus (fun t : (Fin k → Bit) × (Fin l → Fin (p.alice x).krausCount) => amplitude (Fin k → Bit) • K t.1 t.2)
    (uniform_complete K (fun u => product_complete (fun i => aliceKraus (p.alice x) (c.enc s u i)) (fun i => alice_complete _ (c.enc s u i))))

def bob {n : ℕ} (l : ℕ) (p : Protocol n) (y : Input n) :
    Channel (Fin l → Register p.bobShare) (Fin l → Register p.bobMessage) :=
  Pad.ofKraus (fun b : Fin l → Fin (p.bob y).krausCount => product (fun i => (p.bob y).kraus (b i)))
    (product_complete (fun _ => (p.bob y).kraus) (fun _ => (p.bob y).complete))

theorem insert_joint {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (s : Bit) (σ : Operator (A × B)) :
    let V := insertBasis (A:=A) s ⊗ₖ (1 : Operator B)
    V * σ * Vᴴ = (Matrix.of fun (i j : (Qubit × A) × B) => (Basis.pure (Basis.qb s)).matrix i.1.1 j.1.1 *
      σ (i.1.2,i.2) (j.1.2,j.2)) := by
  dsimp only
  ext ⟨⟨q,a⟩,b⟩ ⟨⟨q',a'⟩,b'⟩
  by_cases hq : q = Basis.qb s <;> by_cases hq' : q' = Basis.qb s
    <;> simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,insertBasis,
      Matrix.one_apply,Basis.pure,Matrix.diagonal_apply, Pi.single_apply,apply_ite,ite_mul,
      Finset.sum_ite_eq, hq,hq',Matrix.of_apply]
  exact fun h => (hq' h.symm).elim

theorem single_joint {n : ℕ} (p : Protocol n) (x y : Input n) (s : Bit) :
    joint (aliceKraus (p.alice x) s) (p.bob y).kraus p.shared.matrix =
      p.message x y (Basis.pure (Basis.qb s)).matrix := by
  unfold joint Protocol.message Channel.both
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  let V := insertBasis (A:=Register p.aliceShare) s ⊗ₖ (1 : Operator (Register p.bobShare))
  let T := (p.alice x).kraus a ⊗ₖ (p.bob y).kraus b
  have hc : aliceKraus (p.alice x) s a ⊗ₖ (p.bob y).kraus b = T * V := by
    rw [show T * V = _ from (Matrix.mul_kronecker_mul _ _ _ _).symm]
    simp [aliceKraus]
  rw [hc]
  let X : Operator ((Qubit × Register p.aliceShare) × Register p.bobShare) :=
    Matrix.of fun i j => (Basis.pure (Basis.qb s)).matrix i.1.1 j.1.1 *
      p.shared.matrix (i.1.2,i.2) (j.1.2,j.2)
  change T * V * p.shared.matrix * (T * V)ᴴ = T * X * Tᴴ
  have he : V * p.shared.matrix * Vᴴ = X := insert_joint s p.shared.matrix
  rw [← he]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Joint message of a uniform local Alice mixture. -/
theorem joint_uniform {I J O P A B U : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    [Fintype U] (K : U → A → Matrix O I ℂ) (L : B → Matrix P J ℂ) (σ : Operator (I × J)) :
    joint (fun ua : U × A => amplitude U • K ua.1 ua.2) L σ =
      Coset.mix (fun u => joint (K u) L σ) := by
  unfold joint Coset.mix
  rw [Fintype.sum_prod_type]
  simp only [Matrix.smul_kronecker, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    amp_sq, ← Finset.smul_sum]

def grouped {A B : Type} (l : ℕ) :
    ((Fin l → A) × (Fin l → B)) ≃ Coset.TensorIdx (A × B) l :=
  (zip l).trans (wordEquiv (A × B) l).symm

/-- The senders initially share independent copies of the old resource. -/
def shared {n : ℕ} (l : ℕ) (p : Protocol n) :
    Density ((Fin l → Register p.aliceShare) × (Fin l → Register p.bobShare)) :=
  let v (_ : Fin l) := p.shared
  Pad.rebaseDensity (grouped l) ⟨_,(Coset.tensor_density l v).1,(Coset.tensor_density l v).2⟩

theorem grouped_tensor {A B : Type} {l : ℕ} (σ : Fin l → Operator (A × B)) :
    (Coset.tensorMatrix l σ).submatrix (grouped l) (grouped l) =
      (product σ).submatrix (zip l) (zip l) := by
  rw [← tensor_reindex]
  ext i j
  simp [Matrix.submatrix_apply,grouped]

theorem shared_eq {n : ℕ} (l : ℕ) (p : Protocol n) :
    (shared l p).matrix =
    (product (fun _ => p.shared.matrix)).submatrix (zip l) (zip l) :=
  grouped_tensor _

theorem both_encoded {n l k : ℕ} (p : Protocol n) (x y : Input n) (c : GoodCode l k) (s : Bit) :
    (alice p x c s).both (bob l p y) (shared l p).matrix =
    (Coset.encodedState c (fun b => Basis.messages p x y (Basis.pure (Basis.qb b))) s).matrix.submatrix
      (grouped l) (grouped l) := by
  rw [alice,bob,ofKraus_joint]
  let K (u : Fin k → Bit) (a : Fin l → Fin (p.alice x).krausCount) :=
    product (fun i => aliceKraus (p.alice x) (c.enc s u i) (a i))
  let L (b : Fin l → Fin (p.bob y).krausCount) := product (fun i => (p.bob y).kraus (b i))
  rw [joint_uniform K L,shared_eq]
  have hw (u : Fin k → Bit) := joint_product (fun i => aliceKraus (p.alice x) (c.enc s u i))
    (fun _ => (p.bob y).kraus) (fun _ => p.shared.matrix)
  change Coset.mix (fun u => joint (K u) L _) = _
  unfold K L
  simp_rw [hw]
  change Coset.mix _ = (Coset.mix _).submatrix _ _
  ext i j
  simp only [Coset.mix, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  have he := grouped_tensor (fun i => p.message x y (Basis.pure (Basis.qb (c.enc s u i))).matrix)
  simpa only [single_joint, Basis.messages_matrix, Matrix.submatrix_apply] using
    (congrFun (congrFun he.symm i) j)

/-- Two simultaneous local encoders for a classical bit with quantum
messages. Only Alice knows the bit. All four register sizes are charged. -/
structure BitProtocol (n : ℕ) where
  aliceShare : ℕ
  bobShare : ℕ
  aliceMessage : ℕ
  bobMessage : ℕ
  shared : Density (Register aliceShare × Register bobShare)
  alice : Input n → Bit → Channel (Register aliceShare) (Register aliceMessage)
  bob : Input n → Channel (Register bobShare) (Register bobMessage)
  recover : Input n → Input n → Channel (Register aliceMessage × Register bobMessage) Qubit

abbrev BitProtocol.Messages {n : ℕ} (p : BitProtocol n) := Register p.aliceMessage × Register p.bobMessage

def BitProtocol.message {n : ℕ} (p : BitProtocol n) (x y : Input n) (s : Bit) : Operator p.Messages :=
  (p.alice x s).both (p.bob y) p.shared.matrix

def BitProtocol.Errors {n : ℕ} (p : BitProtocol n) (f : Input n → Input n → Bool) (ε : ℝ) : Prop :=
  (∀ x y, f x y = true → ∀ s j : Bit, j ≠ s →
    (((p.recover x y).action (p.message x y s)) (Basis.qb j) (Basis.qb j)).re ≤ ε) ∧
  ∀ x y, f x y = false → traceNorm (p.message x y 0 - p.message x y 1) / 2 ≤ ε

def BitProtocol.cost {n : ℕ} (p : BitProtocol n) : ℕ :=
  p.aliceMessage + p.bobMessage + p.aliceShare + p.bobShare

/-- Writing `l` registers of `a` qubits as one register of `la` qubits. -/
def registerWord (l a : ℕ) : Register (l*a) ≃ (Fin l → Register a) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin,Fintype.card_fun,Register]
    rw [← pow_mul, mul_comm])

def msgBasis {n : ℕ} (p : Protocol n) (l : ℕ) :
    (Register (l*p.aliceMessage) × Register (l*p.bobMessage)) ≃ Coset.TensorIdx p.Messages l :=
  ((registerWord l p.aliceMessage).prodCongr (registerWord l p.bobMessage)).trans (grouped l)

/-- The simultaneous bit protocol on explicit physical registers. Each
party uses exactly `l` copies of its original message and shared register. -/
def amplifiedBitProtocol {n l k : ℕ} (p : Protocol n) (c : GoodCode l k) : BitProtocol n where
  aliceShare := l*p.aliceShare
  bobShare := l*p.bobShare
  aliceMessage := l*p.aliceMessage
  bobMessage := l*p.bobMessage
  shared := Pad.rebaseDensity ((registerWord l p.aliceShare).prodCongr (registerWord l p.bobShare)) (shared l p)
  alice x s := Pad.rebase (registerWord l p.aliceShare) (registerWord l p.aliceMessage) (alice p x c s)
  bob y := Pad.rebase (registerWord l p.bobShare) (registerWord l p.bobMessage) (bob l p y)
  recover x y := Pad.rebase (msgBasis p l) (.refl Qubit) (Basis.decoder (p.recover x y) c)

theorem amplified_message {n l k : ℕ} (p : Protocol n) (c : GoodCode l k) (x y : Input n) (s : Bit) :
    (amplifiedBitProtocol p c).message x y s =
      (Coset.encodedState c (fun b => Basis.messages p x y (Basis.pure (Basis.qb b))) s).matrix.submatrix
        (msgBasis p l) (msgBasis p l) := by
  unfold amplifiedBitProtocol BitProtocol.message Pad.rebaseDensity
  rw [Pad.rebase_both, both_encoded]
  rfl

theorem amplified_cost {n l k : ℕ} (p : Protocol n) (c : GoodCode l k) :
    (amplifiedBitProtocol p c).cost = l*p.cost := by
  unfold BitProtocol.cost Protocol.cost amplifiedBitProtocol
  dsimp only
  ring

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem traceNorm_submatrix {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : A ≃ B) (M : Operator B) : traceNorm (M.submatrix e e) = traceNorm M := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self M
  have hs : (CFC.sqrt (Mᴴ*M)).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hroot : CFC.sqrt ((Mᴴ*M).submatrix e e) = (CFC.sqrt (Mᴴ*M)).submatrix e e := by
    apply (CFC.sqrt_eq_iff _ _ (hp.submatrix e).nonneg (hs.submatrix e).nonneg).2
    rw [Matrix.submatrix_mul_equiv, CFC.sqrt_mul_sqrt_self _ hp.nonneg]
  rw [Coset.traceNorm_eq_matrixTraceNorm, Coset.traceNorm_eq_matrixTraceNorm]
  unfold Coset.matrixTraceNorm
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hroot]
  exact congrArg Complex.re (e.sum_comp (fun i => (CFC.sqrt (Mᴴ*M)) i i))

theorem amplified_errors {n l k q : ℕ} (p : Protocol n) (c : GoodCode l k)
    (hl : l=20*q) (f : Input n → Input n → Bool) (h : p.Errors f (1/100)) :
    (amplifiedBitProtocol p c).Errors f (1/2^q) := by
  constructor
  · intro x y hy s j hjs
    rw [amplified_message]
    change (((Pad.rebase (msgBasis p l) (.refl Qubit) (Basis.decoder (p.recover x y) c)).action _)
        (Basis.qb j) (Basis.qb j)).re ≤ _
    rw [Pad.rebase_action]
    change (((Basis.decoder (p.recover x y) c).action _) (Basis.qb j) (Basis.qb j)).re ≤ _
    rw [Basis.decoder_wrong _ _ _ hjs]
    exact Basis.protocol_amplified_correct h x y hy c hl s
  · intro x y hf
    rw [amplified_message, amplified_message]
    let output (s : Bit) := (Coset.encodedState c (fun b => Basis.messages p x y (Basis.pure (Basis.qb b))) s).matrix
    change traceNorm ((output 0 - output 1).submatrix (msgBasis p l) (msgBasis p l)) / 2 ≤ _
    rw [traceNorm_submatrix]
    exact Basis.protocol_amplified_private h x y hf c hl

/-- Amplifying a bit extracted from a quantum secret costs exactly the 200
independent copies per input bit required by the code. -/
theorem exists_amplified {n : ℕ} (p : Protocol n) (f : Input n → Input n → Bool)
    (h : p.Errors f (1/100)) :
    ∃ b : BitProtocol n, b.Errors f (1 / 2 ^ (10*(n+1))) ∧ b.cost = 200*(n+1)*p.cost := by
  obtain ⟨nested,-⟩ := Coset.exists_nested_amplifier n
  let c := nested.toGoodCode
  exact ⟨amplifiedBitProtocol p c, amplified_errors p c (by ring) f h, amplified_cost p c⟩

end
end CDS.Quantum.Parallel
