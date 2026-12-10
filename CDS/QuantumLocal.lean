import CDS.QuantumPadRegister
import FRouting.FiniteKrausTensor

/-! Composition and independent products of simultaneous quantum encoders.
The shared input can be entangled. Only independent copies are tensored. -/

namespace CDS.Quantum.Local
open Matrix
open scoped ComplexOrder BigOperators Kronecker MatrixOrder Matrix.Norms.L2Operator Classical
noncomputable section

def underlying {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (C : Channel I O) : FRouting.FiniteKrausChannel (Fin C.krausCount) I O :=
  ⟨C.kraus, C.complete⟩

def physical {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
    (C : FRouting.FiniteKrausChannel K I O) : Channel I O :=
  Pad.ofKraus C.kraus C.completeness

theorem physical_action {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] (C : FRouting.FiniteKrausChannel K I O) (X : Operator I) :
    (physical C).action X = C.action X := by
  rw [physical, Pad.ofKraus_action, FRouting.FiniteKrausChannel.action_apply]

theorem tensor_both {I J O P : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype P]
    [DecidableEq I] [DecidableEq J] [DecidableEq O] [DecidableEq P]
    (A : Channel I O) (B : Channel J P) (X : Operator (I × J)) :
    ((underlying A).tensor (underlying B)).action X = A.both B X := by
  rw [FRouting.FiniteKrausChannel.action_apply, Fintype.sum_prod_type]
  rfl

variable {I I' O J J' P : Type} [Fintype I] [Fintype I'] [Fintype O]
  [Fintype J] [Fintype J'] [Fintype P]
  [DecidableEq I] [DecidableEq I'] [DecidableEq O]
  [DecidableEq J] [DecidableEq J'] [DecidableEq P]

def seq (A : Channel I I') (B : Channel I' O) : Channel I O :=
  physical ((underlying B).comp (underlying A))

def tensor (A : Channel I O) (B : Channel J P) : Channel (I × J) (O × P) :=
  physical ((underlying A).tensor (underlying B))

theorem tensor_action (A : Channel I O) (B : Channel J P) (X : Operator (I × J)) :
    (tensor A B).action X = A.both B X :=
  (physical_action _ _).trans (tensor_both A B X)

theorem seq_action (A : Channel I I') (B : Channel I' O) (X : Operator I) :
    (seq A B).action X = B.action (A.action X) := by
  rw [seq, physical_action, FRouting.FiniteKrausChannel.comp_action]
  simp only [FRouting.FiniteKrausChannel.action_apply]
  rfl

omit [DecidableEq O] [DecidableEq P] in
theorem reindexed_both {A B : Type} [Fintype A] [Fintype B]
    (K : A → Matrix O I ℂ) (L : B → Matrix P J ℂ)
    (hK : ∑ k, (K k)ᴴ * K k = 1) (hL : ∑ k, (L k)ᴴ * L k = 1)
    (X : Operator (I × J)) :
    (Pad.ofKraus K hK).both (Pad.ofKraus L hL) X =
      ∑ a, ∑ b, (K a ⊗ₖ L b) * X * (K a ⊗ₖ L b)ᴴ := by
  let F a b := (K a ⊗ₖ L b) * X * (K a ⊗ₖ L b)ᴴ
  change (∑ a : Fin (Fintype.card A), ∑ b : Fin (Fintype.card B),
    F ((Fintype.equivFin A).symm a) ((Fintype.equivFin B).symm b)) = _
  have H (a : A) := (Fintype.equivFin B).symm.sum_comp (F a)
  simp_rw [H]
  exact (Fintype.equivFin A).symm.sum_comp (fun a => ∑ b, F a b)

theorem seq_both (A : Channel I I') (B : Channel J J') (C : Channel I' O)
    (D : Channel J' P) (X : Operator (I × J)) :
    (seq A C).both (seq B D) X = C.both D (A.both B X) := by
  unfold seq physical
  rw [reindexed_both]
  simp only [FRouting.FiniteKrausChannel.comp_kraus, underlying,
    Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul, Fintype.sum_prod_type]
  unfold Channel.both
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Group first-party registers together and second-party registers together. -/
def group (I J I' J' : Type) := Equiv.prodProdProdComm I I' J J'

def pair {A B C D : Type} (X : Operator (A × B)) (Y : Operator (C × D)) :
    Operator ((A × C) × (B × D)) :=
  (X ⊗ₖ Y).submatrix (group A B C D) (group A B C D)

def pairDensity {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (X : Density (A × B)) (Y : Density (C × D)) : Density ((A × C) × (B × D)) where
  matrix := pair X.matrix Y.matrix
  positive := (X.positive.kronecker Y.positive).submatrix _
  trace_one := by
    change (∑ i, (X.matrix ⊗ₖ Y.matrix) (group A B C D i) (group A B C D i)) = 1
    rw [(group A B C D).sum_comp (fun i => (X.matrix ⊗ₖ Y.matrix) i i)]
    change (X.matrix ⊗ₖ Y.matrix).trace = 1
    rw [Matrix.trace_kronecker, X.trace_one, Y.trace_one, mul_one]

/-- The state with separate senders running two protocols in parallel is the
product of their joint states with Alice's and Bob's wires grouped by sender. -/
theorem tensor_both_pair {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (F : Channel I O) (G : Channel J P) (H : Channel A C) (L : Channel B D)
    (X : Operator (I × J)) (Y : Operator (A × B)) :
    (tensor F H).both (tensor G L) (pair X Y) = pair (F.both G X) (H.both L Y) := by
  unfold tensor physical
  rw [reindexed_both]
  simp only [FRouting.FiniteKrausChannel.tensor_kraus, underlying]
  have hk (f : Matrix O I ℂ) (h : Matrix C A ℂ) (g : Matrix P J ℂ) (l : Matrix D B ℂ) :
      (f ⊗ₖ h) ⊗ₖ (g ⊗ₖ l) = ((f ⊗ₖ g) ⊗ₖ (h ⊗ₖ l)).submatrix (group O P C D) (group I J A B) := by
    ext ⟨⟨o,c⟩,p,d⟩ ⟨⟨i,a⟩,j,b⟩
    change (f o i * h c a) * (g p j * l d b) = (f o i * g p j) * (h c a * l d b)
    ring
  simp_rw [hk]
  unfold pair
  simp only [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Fintype.sum_prod_type]
  ext u v
  simp only [Channel.both, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  conv_lhs => arg 2; ext f; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [Matrix.conjTranspose_kronecker]

/-- Two local maps of a fixed shared state. `X` and `Y` are the classical
information locally available to each sender before the simultaneous send. -/
structure Source (X Y A B L R : Type) [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype A] [Fintype B] where
  shared : Density (L × R)
  alice : X → Channel L A
  bob : Y → Channel R B

namespace Source
variable {X Y A B C D L R S T : Type}
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
variable [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

def view (p : Source X Y A B L R) (x : X) (y : Y) := (p.alice x).both (p.bob y) p.shared.matrix

def map (p : Source X Y A B L R) (F : X → Channel A C) (G : Y → Channel B D) :
    Source X Y C D L R := ⟨p.shared, fun x => seq (p.alice x) (F x), fun y => seq (p.bob y) (G y)⟩

theorem map_view (p : Source X Y A B L R) (F : X → Channel A C) (G : Y → Channel B D)
    (x : X) (y : Y) : (map p F G).view x y = (F x).both (G y) (p.view x y) :=
  seq_both _ _ _ _ _

def together (p : Source X Y A B L R) (q : Source X Y C D S T) :
    Source X Y (A × C) (B × D) (L × S) (R × T) :=
  ⟨pairDensity p.shared q.shared, fun x => tensor (p.alice x) (q.alice x),
    fun y => tensor (p.bob y) (q.bob y)⟩

theorem together_view (p : Source X Y A B L R) (q : Source X Y C D S T) (x : X) (y : Y) :
    (p.together q).view x y = pair (p.view x y) (q.view x y) :=
  tensor_both_pair _ _ _ _ _ _

end Source

end
end CDS.Quantum.Local
