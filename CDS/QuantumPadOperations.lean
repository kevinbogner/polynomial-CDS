import CDS.QuantumPadBit
import CDS.QuantumLocal

namespace CDS.Quantum.Pad

open Matrix
open scoped BigOperators ComplexOrder Kronecker Classical

noncomputable section

variable {I J O P : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [Fintype P] [DecidableEq P]

def unitaryChannel (U : Operator I) (hU : Uᴴ * U = 1) : Channel I I :=
  ofKraus (fun _ : Unit => U) (by simpa using hU)

theorem unitary_action (U : Operator I) (hU : Uᴴ * U = 1) (M : Operator I) :
    (unitaryChannel U hU).action M = U * M * Uᴴ := by
  rw [unitaryChannel, ofKraus_action]
  simp

def idChannel (I : Type) [Fintype I] [DecidableEq I] : Channel I I :=
  unitaryChannel 1 (by simp)

theorem id_action (M : Operator I) : (idChannel I).action M = M := by
  simp [idChannel, unitary_action]

def encryptChannel (k : Key) := unitaryChannel (pauli k) (pauli_adjoint_mul k)

theorem encrypt_action (k : Key) (M : Operator Qubit) :
    (encryptChannel k).action M = cipher k M := unitary_action _ _ _

omit [DecidableEq P] in
set_option maxHeartbeats 1400000 in
theorem carry {Q Q' : Type} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
    (U : Channel Q Q') (A : Channel I O) (B : Channel J P) (X : Operator Q) (σ : Operator (I × J)) :
    (Local.tensor U A).both B
        ((X ⊗ₖ σ).submatrix (Equiv.prodAssoc Q I J) (Equiv.prodAssoc Q I J)) =
      (U.action X ⊗ₖ A.both B σ).submatrix (Equiv.prodAssoc Q' O P) (Equiv.prodAssoc Q' O P) := by
  let e := Equiv.prodAssoc Q I J
  let o := Equiv.prodAssoc Q' O P
  have assoc (u : Matrix Q' Q ℂ) (a : Matrix O I ℂ) (b : Matrix P J ℂ) :
      (u ⊗ₖ a) ⊗ₖ b = (u ⊗ₖ (a ⊗ₖ b)).submatrix o e := by
    ext ⟨⟨g,i⟩,j⟩ ⟨⟨h,k⟩,l⟩
    exact mul_assoc _ _ _
  have branch (u : Matrix Q' Q ℂ) (a : Matrix O I ℂ) (b : Matrix P J ℂ) :
      ((u ⊗ₖ a) ⊗ₖ b) * ((X ⊗ₖ σ).submatrix e e) * ((u ⊗ₖ a) ⊗ₖ b)ᴴ =
      ((u * X * uᴴ) ⊗ₖ ((a ⊗ₖ b) * σ * (a ⊗ₖ b)ᴴ)).submatrix o o := by
    rw [assoc u a b, Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  unfold Local.tensor Local.physical
  rw [left_ofKraus]
  simp only [FRouting.FiniteKrausChannel.tensor_kraus, Local.underlying, Fintype.sum_prod_type]
  change (∑ u : Fin U.krausCount, ∑ a : Fin A.krausCount, ∑ b : Fin B.krausCount,
    ((U.kraus u ⊗ₖ A.kraus a) ⊗ₖ B.kraus b) * ((X ⊗ₖ σ).submatrix e e) *
      ((U.kraus u ⊗ₖ A.kraus a) ⊗ₖ B.kraus b)ᴴ) = _
  simp_rw [branch]
  ext i j
  simp only [Channel.action, Channel.both, Matrix.sum_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply]
  have sums {U A B : Type} [Fintype U] [Fintype A] [Fintype B] (f : U → ℂ) (g : A → B → ℂ) :
      (∑ u, ∑ a, ∑ b, f u * g a b) = (∑ u, f u) * (∑ a, ∑ b, g a b) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  exact sums (fun u : Fin U.krausCount => (U.kraus u * X * (U.kraus u)ᴴ) (o i).1 (o j).1)
    (fun a : Fin A.krausCount => fun b : Fin B.krausCount =>
      ((A.kraus a ⊗ₖ B.kraus b) * σ * (A.kraus a ⊗ₖ B.kraus b)ᴴ) (o i).2 (o j).2)

end
end CDS.Quantum.Pad
