module

public import CDS.QuantumPadEncode

@[expose] public section

namespace CDS.Quantum.Pad

open Matrix
open scoped BigOperators ComplexOrder Kronecker

noncomputable section

def rebaseDensity {I J : Type} [Fintype I] [Fintype J] (e : J ≃ I) (σ : Density I) :
    Density J where
  matrix := σ.matrix.submatrix e e
  positive := σ.positive.submatrix _
  trace_one := (e.sum_comp fun i => σ.matrix i i).trans σ.trace_one

def rebase {I O I' O' : Type} [Fintype I] [DecidableEq I] [Fintype O]
    [Fintype I'] [DecidableEq I'] [Fintype O'] (ei : I' ≃ I) (eo : O' ≃ O)
    (C : Channel I O) : Channel I' O' where
  krausCount := C.krausCount
  kraus k := (C.kraus k).submatrix eo ei
  complete := by
    calc
      _ = (∑ k, (C.kraus k)ᴴ * C.kraus k).submatrix ei ei := by
        ext i j
        simp only [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
          Matrix.sum_apply, Matrix.submatrix_apply]
      _ = _ := by rw [C.complete, Matrix.submatrix_one_equiv]

theorem rebase_action {I O I' O' : Type} [Fintype I] [DecidableEq I] [Fintype O]
    [Fintype I'] [DecidableEq I'] [Fintype O'] (ei : I' ≃ I) (eo : O' ≃ O)
    (C : Channel I O) (M : Operator I) :
    (rebase ei eo C).action (M.submatrix ei ei) = (C.action M).submatrix eo eo := by
  ext i j
  simp only [Channel.action, rebase, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.sum_apply, Matrix.submatrix_apply]
  rfl

theorem rebase_both {I J O P I' J' O' P' : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype O] [Fintype P]
    [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J'] [Fintype O'] [Fintype P']
    (ei : I' ≃ I) (ej : J' ≃ J) (eo : O' ≃ O) (ep : P' ≃ P)
    (C : Channel I O) (D : Channel J P) (M : Operator (I × J)) :
    (rebase ei eo C).both (rebase ej ep D) (M.submatrix (ei.prodCongr ej) (ei.prodCongr ej)) =
      (C.both D M).submatrix (eo.prodCongr ep) (eo.prodCongr ep) := by
  have kr (a : Matrix O I ℂ) (b : Matrix P J ℂ) :
      a.submatrix eo ei ⊗ₖ b.submatrix ep ej =
      (a ⊗ₖ b).submatrix (eo.prodCongr ep) (ei.prodCongr ej) := rfl
  ext i j
  simp only [Channel.both, rebase, kr, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.sum_apply, Matrix.submatrix_apply]
  rfl

end
end CDS.Quantum.Pad
