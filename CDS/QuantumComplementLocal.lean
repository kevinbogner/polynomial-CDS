module

public import CDS.QuantumComplementDilation
public import CDS.QuantumPad

@[expose] public section

/-! Local complementary channels and purification of the shared state. Both
local environments can be transmitted using the original simultaneous round. -/

namespace CDS.Quantum.Complement

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker

noncomputable section

variable {I J O P E F : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype P]
variable [Fintype E] [Fintype F] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] [Fintype I] in
theorem swap_complete (K : E → Matrix O I ℂ) :
    ∑ o, (swap K o)ᴴ * swap K o = ∑ e, (K e)ᴴ * K e := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, swap]
  exact Finset.sum_comm

/-- Send the Kraus index of a local channel and discard its ordinary output. -/
def localEnvironment (K : E → Matrix O I ℂ) (h : ∑ k, (K k)ᴴ * K k = 1) : Channel I E :=
  Pad.ofKraus (swap K) ((swap_complete K).trans h)

theorem localEnvironment_action (K : E → Matrix O I ℂ) (h : ∑ k, (K k)ᴴ * K k = 1)
    (X : Operator I) : (localEnvironment K h).action X = environment K X :=
  (Pad.ofKraus_action _ _ X).trans (sum_swap K X)

theorem local_pair (K : E → Matrix O I ℂ) (L : F → Matrix P J ℂ)
    (hK : ∑ k, (K k)ᴴ * K k = 1) (hL : ∑ j, (L j)ᴴ * L j = 1)
    (X : Operator (I × J)) :
    (localEnvironment K hK).both (localEnvironment L hL) X =
      environment (fun ef : E × F => K ef.1 ⊗ₖ L ef.2) X := by
  classical
  rw [← sum_swap]
  unfold Channel.both localEnvironment
  change (∑ k : Fin (Fintype.card O), ∑ j : Fin (Fintype.card P),
    (swap K ((Fintype.equivFin O).symm k) ⊗ₖ swap L ((Fintype.equivFin P).symm j)) * X *
       (swap K ((Fintype.equivFin O).symm k) ⊗ₖ swap L ((Fintype.equivFin P).symm j))ᴴ) = _
  rw [Fintype.sum_prod_type]
  let term (o : O) (p : P) := (swap K o ⊗ₖ swap L p) * X * (swap K o ⊗ₖ swap L p)ᴴ
  have H (k : O) : ∑ j : Fin (Fintype.card P), term k ((Fintype.equivFin P).symm j) =
      ∑ p, term k p := (Fintype.equivFin P).symm.sum_comp _
  change (∑ k : Fin (Fintype.card O), ∑ j : Fin (Fintype.card P),
    term ((Fintype.equivFin O).symm k) ((Fintype.equivFin P).symm j)) =
      ∑ o : O, ∑ p : P, term o p
  simp_rw [H]
  exact (Fintype.equivFin O).symm.sum_comp (fun o => ∑ p, term o p)

/-- In a purification of the shared state, fixing the purifying index
selects a column of its positive square root. -/
def purificationAmplitude {A : Type} [Fintype A] [DecidableEq A] (σ : Density A) : Operator A :=
  CFC.sqrt σ.matrix

theorem purification_gram {A : Type} [Fintype A] [DecidableEq A] (σ : Density A) :
    purificationAmplitude σ * (purificationAmplitude σ)ᴴ = σ.matrix := by
  have h : (purificationAmplitude σ).IsHermitian := (CFC.sqrt_nonneg σ.matrix).posSemidef.1
  rw [h.eq]
  exact CFC.sqrt_mul_sqrt_self _ σ.positive.nonneg

/-- Purification of an arbitrary shared state on a copy of its own register. -/
def purified {A : Type} [Fintype A] [DecidableEq A] (σ : Density A) : Density (A × A) where
  matrix := Matrix.vecMulVec (fun i => purificationAmplitude σ i.1 i.2)
    (fun j => star (purificationAmplitude σ j.1 j.2))
  positive := Matrix.posSemidef_vecMulVec_self_star _
  trace_one := by
    change (∑ i : A × A, purificationAmplitude σ i.1 i.2 * star (purificationAmplitude σ i.1 i.2)) = 1
    rw [Fintype.sum_prod_type]
    exact (congrArg Matrix.trace (purification_gram σ)).trans σ.trace_one

theorem purified_marginal {A : Type} [Fintype A] [DecidableEq A] (σ : Density A) (a b : A) :
    ∑ j, (purified σ).matrix (a,j) (b,j) = σ.matrix a b :=
  congrFun (congrFun (purification_gram σ) a) b

/-- Insert one column of the shared purification beside the plaintext. -/
def insert (v : O × P → ℂ) : Matrix ((I × O) × P) I ℂ :=
  fun o i => if o.1.1 = i then v (o.1.2,o.2) else 0

omit [Fintype O] [Fintype P] in
theorem insert_action (v : O × P → ℂ) (X : Operator I) (a b : (I × O) × P) :
    (insert (I := I) v * X * (insert (I := I) v)ᴴ) a b = X a.1.1 b.1.1 * (v (a.1.2,a.2) * star (v (b.1.2,b.2))) := by
  classical
  simp [insert, Matrix.mul_apply, Matrix.conjTranspose_apply, ite_mul,
    apply_ite, mul_left_comm, mul_assoc]

theorem insert_purification [DecidableEq O] [DecidableEq P]
    (σ : Density (O × P)) (X : Operator I) :
    (∑ t, insert (I := I) (fun i => purificationAmplitude σ i t) * X *
      (insert (I := I) (fun i => purificationAmplitude σ i t))ᴴ) =
    (fun a b : (I × O) × P => X a.1.1 b.1.1 * σ.matrix (a.1.2,a.2) (b.1.2,b.2)) := by
  ext a b
  simp_rw [Matrix.sum_apply, insert_action, ← Finset.mul_sum]
  exact congrArg (X a.1.1 b.1.1 * ·)
    (congrFun (congrFun (purification_gram σ) (a.1.2,a.2)) (b.1.2,b.2))

/-- The Kraus family of the entire simultaneous message channel. Its index
contains Alice's environment, Bob's environment, and the shared purifier. -/
def jointKraus {n : ℕ} (p : Protocol n) (x y : Input n)
    (t : (Fin (p.alice x).krausCount × Fin (p.bob y).krausCount) ×
       (Register p.aliceShare × Register p.bobShare)) : Matrix p.Messages Qubit ℂ :=
  ((p.alice x).kraus t.1.1 ⊗ₖ (p.bob y).kraus t.1.2) *
    insert (fun i => purificationAmplitude p.shared i t.2)

theorem conjugate_comp {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (K : Matrix C B ℂ) (V : Matrix B A ℂ) (X : Operator A) :
    (K * V) * X * (K * V)ᴴ = K * (V * X * Vᴴ) * Kᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem jointKraus_action {n : ℕ} (p : Protocol n) (x y : Input n) (X : Operator Qubit) :
    (∑ t, jointKraus p x y t * X * (jointKraus p x y t)ᴴ) = p.message x y X := by
  unfold Protocol.message Channel.both
  rw [← insert_purification]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  exact conjugate_comp _ _ _

/-- The local complementary encoders run on the pure shared state with
amplitude `v`. Their joint message is exactly the complement of the original
two message channels after inserting that resource. -/
theorem pure_local_complement
    {A B : Type} [Fintype A] [Fintype B] (K : E → Matrix O (I × A) ℂ)
    (L : F → Matrix P B ℂ) [DecidableEq A] [DecidableEq B]
    (hK : ∑ k, (K k)ᴴ * K k = 1) (hL : ∑ l, (L l)ᴴ * L l = 1)
    (v : A × B → ℂ) (X : Operator I) :
    (localEnvironment K hK).both (localEnvironment L hL)
      (fun a b : (I × A) × B => X a.1.1 b.1.1 *
        (v (a.1.2,a.2) * star (v (b.1.2,b.2)))) =
      environment (fun ef : E × F => (K ef.1 ⊗ₖ L ef.2) * insert (I := I) v) X := by
  have hins : (fun a b : (I × A) × B => X a.1.1 b.1.1 *
      (v (a.1.2,a.2) * star (v (b.1.2,b.2)))) =
      insert (I := I) v * X * (insert (I := I) v)ᴴ :=
    funext fun a => funext fun b => (insert_action v X a b).symm
  rw [hins, local_pair]
  ext i j
  simp only [environment, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- At every private pair of the actual simultaneous input protocol there is
an exact decoder for its full environment, including the purification register. -/
theorem message_private_recovers_environment {n : ℕ} (p : Protocol n) (x y : Input n)
    (σ : Density p.Messages) (h : p.message x y = replace σ) :
    ∃ D : Channel ((Fin (p.alice x).krausCount × Fin (p.bob y).krausCount) ×
         (Register p.aliceShare × Register p.bobShare)) Qubit,
      ∀ X, D.action (environment (jointKraus p x y) X) = X := by
  let K := jointKraus p x y
  have henv (X : Operator Qubit) : environment (swap K) X = X.trace • σ.matrix := by
    rw [environment_swap, jointKraus_action, h]
    rfl
  obtain ⟨D,hD⟩ := recover_of_constant_environment (swap K) (0 : Qubit) σ henv
  exact ⟨D, fun X => (sum_swap K X) ▸ hD X⟩

section PurifierOnAlice

variable {A B T : Type} [Fintype A] [Fintype B] [Fintype T]
variable [DecidableEq A] [DecidableEq B] [DecidableEq T]

/-- Discard the purifying register on Alice's side by recording its basis
index as one more local Kraus index. In the complementary channel Alice
transmits this index coherently. -/
def retainPurifier (K : E → Matrix O (I × A) ℂ) (k : E × T) :
    Matrix O (I × (A × T)) ℂ :=
  fun o z => if z.2.2 = k.2 then K k.1 o (z.1,z.2.1) else 0

omit [Fintype I] [Fintype A] in
theorem retainPurifier_complete (K : E → Matrix O (I × A) ℂ)
    (hK : ∑ k, (K k)ᴴ * K k = 1) :
    ∑ k : E × T, (retainPurifier K k)ᴴ * retainPurifier K k = 1 := by
  ext ⟨i,a,s⟩ ⟨j,b,t⟩
  have H := congrFun (congrFun hK (i,a)) (j,b)
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at H
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, retainPurifier,
    Fintype.sum_prod_type]
  by_cases h : s = t
  · subst t
    simp only [apply_ite, star_zero, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    simpa [Matrix.one_apply, Prod.ext_iff] using H
  · simp [apply_ite, h, Prod.ext_iff]

omit [Fintype O] [Fintype P] [Fintype E] [Fintype F] [DecidableEq A] [DecidableEq B] in
/-- Moving the purification register into Alice's environment reproduces
the original Kraus operator selected by the three environment indices. -/
theorem retainPurifier_amplitude (K : E → Matrix O (I × A) ℂ) (L : F → Matrix P B ℂ)
    (v : A × B → T → ℂ) (k : E) (l : F) (t : T) :
    (retainPurifier K (k,t) ⊗ₖ L l) *
        insert (I := I) (fun u : (A × T) × B => v (u.1.1,u.2) u.1.2) =
      (K k ⊗ₖ L l) * insert (I := I) (fun u => v u t) := by
  ext o i
  simp only [Matrix.mul_apply, insert, Fintype.sum_prod_type, mul_ite, mul_zero]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : j = i <;> simp [h, retainPurifier, ite_mul]

/-- The actual complementary messages are prepared by two local encoders.
The purifying copy belongs to Alice. Regrouping its index identifies the
message operator with the complementary channel of the original protocol. -/
theorem mixed_local_complement
    (K : E → Matrix O (I × A) ℂ) (L : F → Matrix P B ℂ)
    (hK : ∑ k, (K k)ᴴ * K k = 1) (hL : ∑ l, (L l)ᴴ * L l = 1)
    (σ : Density (A × B)) (X : Operator I) :
    let T := A × B
    let v := fun u : (A × T) × B => purificationAmplitude σ (u.1.1,u.2) u.1.2
    let G := fun r : (E × T) × F =>
      (K r.1.1 ⊗ₖ L r.2) * insert (I := I) (fun i => purificationAmplitude σ i r.1.2)
    (localEnvironment (retainPurifier K) (retainPurifier_complete K hK)).both
       (localEnvironment L hL)
      (fun a b : (I × (A × T)) × B => X a.1.1 b.1.1 *
        (v (a.1.2,a.2) * star (v (b.1.2,b.2)))) = environment G X := by
  dsimp only
  rw [pure_local_complement (retainPurifier K) L (retainPurifier_complete K hK) hL
    (fun u : (A × (A × B)) × B => purificationAmplitude σ (u.1.1,u.2) u.1.2) X]
  congr 1
  funext r
  exact retainPurifier_amplitude K L (purificationAmplitude σ) r.1.1 r.2 r.1.2

end PurifierOnAlice

end
end CDS.Quantum.Complement
