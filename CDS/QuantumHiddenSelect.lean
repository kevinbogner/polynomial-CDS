import CDS.QuantumHiddenView
import CDS.QuantumLocal
import FRouting.FiniteKrausPartialTrace

/-! Local implementation of the choice between the two teleported banks.
Alice announces both masked Bell outcomes. Bob keeps the selected quantum
bank and sends its position with a fresh Pauli applied. -/

namespace CDS.Quantum.Hidden
open Matrix Teleport Local
open scoped BigOperators Kronecker Matrix.Norms.L2Operator Classical ComplexOrder
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

def posEmbed (j : Bool) : Matrix (Bool × Qubits α) (Qubits α) ℂ :=
  fun i k => if i.1 = j then (1 : Operator (Qubits α)) i.2 k else 0

theorem posIso (j : Bool) : (posEmbed (α := α) j)ᴴ * posEmbed (α := α) j = 1 := by
  ext i k
  simp [posEmbed, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, eq_comm]

def tagged (j : Bool) (p : BellKey α) : Channel (Qubits α) (Bool × Qubits α) :=
  Local.physical (FRouting.FiniteKrausChannel.ofIsometry (posEmbed (α := α) j * tensorPauli p)
    (by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (posEmbed (α := α) j)ᴴ, posIso, Matrix.one_mul, tensorPauli_isometry]))

theorem tag_action (j : Bool) (p : BellKey α) (X : Operator (Qubits α)) :
    (tagged j p).action X = Pad.basisProjector j ⊗ₖ mask p X := by
  rw [tagged, physical_action, FRouting.FiniteKrausChannel.ofIsometry_action]
  have H (M : Operator (Qubits α)) :
      posEmbed (α := α) j * M * (posEmbed (α := α) j)ᴴ = Pad.basisProjector j ⊗ₖ M := by
    ext ⟨b,i⟩ ⟨c,k⟩
    by_cases h : b = j <;> by_cases hh : c = j <;>
      simp [posEmbed, Pad.basisProjector, Matrix.single_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.one_apply,
        h, hh, ite_mul, mul_ite, eq_comm] <;> grind
  rw [← H, Matrix.conjTranspose_mul]
  simp only [mask, Matrix.mul_assoc]

def select (hit : Bool) : Channel (Qubits α × Qubits α) (Qubits α) :=
  if hit then physical (FRouting.FiniteKrausChannel.discardFirst _ _)
  else physical (FRouting.FiniteKrausChannel.discardSecond _ _)

theorem select_tensor (hit : Bool) (X Y : Operator (Qubits α)) (hx : X.trace = 1) (hy : Y.trace = 1) :
    (select hit).action (X ⊗ₖ Y) = (if hit then Y else X) := by
  cases hit
  · rw [select, ite_eq_right Bool.false_ne_true, physical_action, FRouting.FiniteKrausChannel.discardSecond_action]
    ext i j
    simp only [FRouting.environmentPartialTrace_apply, Matrix.kronecker_apply]
    change (∑ k, X i j * Y k k) = X i j
    rw [← Finset.mul_sum]; change X i j * Y.trace = X i j; rw [hy, mul_one]
  · rw [select, ite_eq_left rfl, physical_action, FRouting.FiniteKrausChannel.discardFirst_action]
    ext i j
    simp only [FRouting.firstFactorPartialTrace_apply, Matrix.kronecker_apply]
    change (∑ k, X k k * Y i j) = Y i j
    rw [← Finset.sum_mul]; change X.trace * Y i j = Y i j; rw [hx, one_mul]

theorem mask_trace (p : BellKey α) (X : Operator (Qubits α)) : (mask p X).trace = X.trace := by
  rw [mask, Matrix.trace_mul_cycle, tensorPauli_isometry, Matrix.one_mul]

abbrev Positions (α : Type) := BellKey α × BellKey α

def announceKeys {U V : Type} (a : U → BellKey α) (b : V → BellKey α) (s : Seed α)
    (k : U × V) : Positions α := (announce false (a k.1) (b k.2) s).1

def sendBank (hit : Bool) (s : Seed α) : Channel (Qubits α × Qubits α) (Bool × Qubits α) :=
  seq (select hit) (tagged (s.1 ^^ hit) (if hit then s.2.2 else s.2.1))

def letter (v : Label α) (X : Operator (Qubits α)) : Operator (Positions α × (Bool × Qubits α)) :=
  Pad.basisProjector v.1 ⊗ₖ (Pad.basisProjector v.2 ⊗ₖ X)

theorem basis_pair {U V : Type} [DecidableEq U] [DecidableEq V]
    (u : U) (v : V) :
    Pad.basisProjector u ⊗ₖ Pad.basisProjector v = Pad.basisProjector (u,v) := by
  rw [Pad.basisProjector, Pad.basisProjector, Matrix.single_kronecker_single]
  simp [Pad.basisProjector]

theorem pair_kron {A B C D : Type} (X : Operator A) (Y : Operator B) (Z : Operator C)
    (T : Operator D) : pair (X ⊗ₖ Y) (Z ⊗ₖ T) = (X ⊗ₖ Z) ⊗ₖ (Y ⊗ₖ T) := by
  ext ⟨⟨a,c⟩,b,d⟩ ⟨⟨a',c'⟩,b',d'⟩
  change (X a a' * Y b b') * (Z c c' * T d d') = (X a a' * Z c c') * (Y b b' * T d d')
  ring

/-- For fixed raw Bell outcomes and fixed shared random seed, the two local
channels produce the correct publicly labeled Pauli conjugate of the chosen state. -/
theorem select_branches {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    [Nonempty U] [Nonempty V] (a : U → BellKey α) (b : V → BellKey α)
    (hit : Bool) (s : Seed α) (u : U) (v : V) (X Y : Operator (Qubits α))
    (hx : X.trace = 1) (hy : Y.trace = 1) :
    (Pad.classicalChannel (announceKeys a b s)).both (sendBank hit s)
      (pair (Pad.basisProjector u ⊗ₖ mask (a u) X) (Pad.basisProjector v ⊗ₖ mask (b v) Y)) =
      letter (announce hit (a u) (b v) s) (mask (selectedKey (announce hit (a u) (b v) s))
        (if hit then Y else X)) := by
  rw [pair_kron, basis_pair, Pad.both_tensor, Pad.classical_projector, sendBank, seq_action,
    select_tensor _ _ _ ((mask_trace _ _).trans hx) ((mask_trace _ _).trans hy), tag_action]
  have h := selected_mask hit (a u) (b v) s X Y
  cases hit <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> rw [← h] <;> rfl

theorem sum_raw_labels (hit : Bool) (a b : BellKey α) (X Y : Operator (Qubits α)) :
    (∑ s : Seed α, letter (announce hit a b s) (mask (selectedKey (announce hit a b s))
      (if hit then Y else X))) =
      ∑ v : Label α, letter v (mask (selectedKey v) (if hit then Y else X)) :=
  (labelsEquiv hit a b).sum_comp (fun v => letter v (mask (selectedKey v) (if hit then Y else X)))

def rawView {U : Type} [Fintype U] [DecidableEq U] (a : U → BellKey α) (X : Operator (Qubits α)) :=
  ∑ u, Pad.basisProjector u ⊗ₖ ((Fintype.card U : ℂ)⁻¹ • mask (a u) X)

def rawAverage (U V : Type) [Fintype U] [Fintype V] {M : Type} [AddCommMonoid M] [Module ℂ M]
    (F : U → V → M) := ((Fintype.card U : ℂ)⁻¹ * (Fintype.card V : ℂ)⁻¹) • ∑ u, ∑ v, F u v

private theorem pair_average {A B C D U V : Type} [Fintype U] [Fintype V]
    (F : U → Operator (A × B)) (G : V → Operator (C × D)) (c d : ℂ) :
    pair (∑ u, c • F u) (∑ v, d • G v) = (c*d) • ∑ u, ∑ v, pair (F u) (G v) := by
  ext i j
  simp only [pair, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [mul_mul_mul_comm, Finset.sum_mul]

theorem selected_view {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    [Nonempty U] [Nonempty V] (a : U → BellKey α) (b : V → BellKey α)
    (hit : Bool) (s : Seed α) (X Y : Operator (Qubits α)) (hx : X.trace = 1) (hy : Y.trace = 1) :
    (Pad.classicalChannel (announceKeys a b s)).both (sendBank hit s)
      (pair (rawView a X) (rawView b Y)) =
      rawAverage U V (fun u v => letter (announce hit (a u) (b v) s)
        (mask (selectedKey (announce hit (a u) (b v) s)) (if hit then Y else X))) := by
  simp only [rawView, Matrix.kronecker_smul]
  rw [pair_average, Pad.both_smul, Pad.both_sum]
  simp_rw [Pad.both_sum, select_branches a b hit s _ _ X Y hx hy]
  rfl

/-- After averaging over masks and the swap, even a referee who keeps the
entire classical transcript only sees a reversible encoding of the selected state. -/
theorem sum_seed_view {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    (a : U → BellKey α) (b : V → BellKey α) (hit : Bool) (X Y : Operator (Qubits α)) :
    (∑ s : Seed α, rawAverage U V (fun u v => letter (announce hit (a u) (b v) s)
      (mask (selectedKey (announce hit (a u) (b v) s)) (if hit then Y else X)))) =
      ∑ w : Label α, letter w (mask (selectedKey w) (if hit then Y else X)) := by
  unfold rawAverage
  rw [← Finset.smul_sum, Finset.sum_comm]
  conv_lhs => arg 2; arg 2; ext u; rw [Finset.sum_comm]
  simp_rw [sum_raw_labels]
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  field_simp [Fintype.card_ne_zero]
  simp


end
end CDS.Quantum.Hidden
