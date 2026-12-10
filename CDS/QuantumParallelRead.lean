module

public import CDS.QuantumParallel

@[expose] public section

/-! A bit encoder as a public quantum protocol. Alice measures the secret in
the computational basis before applying the corresponding local channel. -/

namespace CDS.Quantum.Parallel
open Matrix
open scoped BigOperators Kronecker Classical
noncomputable section

variable {A O : Type} [Fintype A] [DecidableEq A] [Fintype O]

theorem insertBasis_orthogonal (s t : Bit) (h : s ≠ t) :
    (insertBasis (A:=A) s)ᴴ * insertBasis (A:=A) t = 0 := by
  ext i j
  simp [insertBasis,Matrix.mul_apply,Matrix.conjTranspose_apply,apply_ite,Ne.symm h]

theorem insertBasis_exhaustive :
    ∑ s : Bit, insertBasis (A:=A) s * (insertBasis (A:=A) s)ᴴ = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> simp [Basis.bit_sum, insertBasis, Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.one_apply,apply_ite,Finset.sum_ite_eq,
    eq_comm]

def readFamily (C : Bit → Channel A O) (u : Σ s, Fin (C s).krausCount) :
    Matrix O (Qubit × A) ℂ := (C u.1).kraus u.2 * (insertBasis (A:=A) u.1)ᴴ

theorem read_complete (C : Bit → Channel A O) :
    ∑ u, (readFamily C u)ᴴ * readFamily C u = 1 := by
  rw [Fintype.sum_sigma]
  change (∑ s, ∑ k, ((C s).kraus k * (insertBasis (A:=A) s)ᴴ)ᴴ *
    ((C s).kraus k * (insertBasis (A:=A) s)ᴴ)) = 1
  have H (s : Bit) (k : Fin (C s).krausCount) :
      ((C s).kraus k * (insertBasis (A:=A) s)ᴴ)ᴴ * ((C s).kraus k * (insertBasis (A:=A) s)ᴴ) =
      insertBasis (A:=A) s * (((C s).kraus k)ᴴ * (C s).kraus k) * (insertBasis (A:=A) s)ᴴ := by
    simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [H,← Matrix.sum_mul,← Matrix.mul_sum]
  simpa only [Channel.complete,Matrix.mul_one] using (insertBasis_exhaustive (A:=A))

def readAlice (C : Bit → Channel A O) : Channel (Qubit × A) O :=
  Pad.ofKraus (readFamily C) (read_complete C)

def BitProtocol.toQuantum {n : ℕ} (p : BitProtocol n) : Protocol n where
  aliceShare := p.aliceShare
  bobShare := p.bobShare
  aliceMessage := p.aliceMessage
  bobMessage := p.bobMessage
  shared := p.shared
  alice x := readAlice (p.alice x)
  bob := p.bob
  recover := p.recover

theorem read_joint {B P : Type} [Fintype B] [DecidableEq B] [Fintype P]
    (C : Bit → Channel A O) (D : Channel B P) (s : Bit) (X : Operator (A × B)) :
    joint (aliceKraus (readAlice C) s) D.kraus X = (C s).both D X := by
  let F (u : Σ t, Fin (C t).krausCount) := ∑ b, ((readFamily C u * insertBasis (A:=A) s) ⊗ₖ D.kraus b) *
    X * ((readFamily C u * insertBasis (A:=A) s) ⊗ₖ D.kraus b)ᴴ
  change (∑ i, F ((Fintype.equivFin _).symm i)) = _
  rw [(Fintype.equivFin _).symm.sum_comp F,Fintype.sum_sigma,Finset.sum_eq_single s]
  · change (∑ k, ∑ b, (((C s).kraus k * (insertBasis (A:=A) s)ᴴ * insertBasis (A:=A) s) ⊗ₖ D.kraus b) *
      X * (((C s).kraus k * (insertBasis (A:=A) s)ᴴ * insertBasis (A:=A) s) ⊗ₖ D.kraus b)ᴴ) = _
    simp only [Matrix.mul_assoc ((C s).kraus _) _ (insertBasis (A:=A) s),insertBasis_complete,Matrix.mul_one,Channel.both]
  · intro t _ h
    simp [F,readFamily,Matrix.mul_assoc ((C t).kraus _) _ (insertBasis (A:=A) s),insertBasis_orthogonal t s h]
  · simp

theorem BitProtocol.toQuantum_basis {n : ℕ} (p : BitProtocol n) (x y : Input n) (s : Bit) :
    p.toQuantum.message x y (Basis.pure (Basis.qb s)).matrix = p.message x y s :=
  (single_joint p.toQuantum x y s).symm.trans (read_joint _ _ _ _)

theorem BitProtocol.toQuantum_recovered {n : ℕ} (p : BitProtocol n) (x y : Input n) (s : Bit) :
    p.toQuantum.recovered x y (Basis.pure (Basis.qb s)).matrix =
      (p.recover x y).action (p.message x y s) := by
  rw [Protocol.recovered,p.toQuantum_basis]; rfl

theorem BitProtocol.toQuantum_probability {n : ℕ} (p : BitProtocol n) (x y : Input n) (s j : Bit) :
    (p.toQuantum.recovered x y (Basis.pure (Basis.qb s)).matrix (Basis.qb j) (Basis.qb j)).re =
      ((p.recover x y).action (p.message x y s) (Basis.qb j) (Basis.qb j)).re := by
  rw [p.toQuantum_recovered]

@[simp] theorem BitProtocol.toQuantum_cost {n : ℕ} (p : BitProtocol n) :
    p.toQuantum.cost = p.cost := rfl
end
end CDS.Quantum.Parallel
