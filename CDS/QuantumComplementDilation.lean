module

public import CDS.QuantumComplement

@[expose] public section

/-! A channel on finite-dimensional registers always admits a
Stinespring environment of dimension at most the product of its input and
output dimensions. We compress the Kraus family through the positive
square root of its Choi matrix. -/

namespace CDS.Quantum.Complement

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator MatrixOrder

noncomputable section

variable {I O S T : Type} [Fintype I] [Fintype O] [Fintype S] [Fintype T]
variable [DecidableEq I] [DecidableEq O]

/-- Matrix coefficients of the channel on input matrix units. -/
def coefficient (K : S → Matrix O I ℂ) (a : O) (i : I) (b : O) (j : I) : ℂ :=
  ∑ k, K k a i * star (K k b j)

omit [Fintype O] [DecidableEq I] [DecidableEq O] in
private theorem kraus_apply (K : S → Matrix O I ℂ) (X : Operator I) (a b : O) :
    (∑ k, K k * X * (K k)ᴴ) a b = ∑ j, ∑ i, X i j * coefficient K a i b j := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul,
    coefficient, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [Fintype I] [DecidableEq I] [DecidableEq O] in
private theorem complete_apply (K : S → Matrix O I ℂ) (i j : I) :
    (∑ k, (K k)ᴴ * K k) i j = ∑ a, coefficient K a j a i := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, coefficient]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- A square family with the same Choi matrix as the given Kraus family. -/
theorem compress_kraus (K : S → Matrix O I ℂ) :
    ∃ L : (O × I) → Matrix O I ℂ,
      ∀ a i b j, coefficient L a i b j = coefficient K a i b j := by
  let V : Matrix (O × I) S ℂ := fun oi k => K k oi.1 oi.2
  let H := V * Vᴴ
  have hH : 0 ≤ H := (Matrix.posSemidef_self_mul_conjTranspose V).nonneg
  let W := CFC.sqrt H
  have hW : W * Wᴴ = H := by
    have hh : W.IsHermitian := (CFC.sqrt_nonneg H).posSemidef.1
    rw [hh.eq]
    exact CFC.sqrt_mul_sqrt_self H hH
  refine ⟨fun k a i => W (a,i) k, ?_⟩
  intro a i b j
  exact congrFun (congrFun hW (a,i)) (b,j)

/-- Compression preserves the channel on every operator and the trace-preserving normalization. -/
theorem bounded_kraus (C : Channel I O) :
    ∃ D : Channel I O, D.krausCount = Fintype.card O * Fintype.card I ∧
      D.action = C.action := by
  classical
  obtain ⟨L,hL⟩ := compress_kraus C.kraus
  let e := Fintype.equivFin (O × I)
  let L' (k : Fin (Fintype.card (O × I))) := L (e.symm k)
  have hc' (a : O) (i : I) (b : O) (j : I) :
      coefficient L' a i b j = coefficient C.kraus a i b j := by
    exact (e.symm.sum_comp (fun k => L k a i * star (L k b j))).trans (hL a i b j)
  have hcomplete : ∑ k, (L' k)ᴴ * L' k = 1 := by
    rw [← C.complete]
    ext i j
    simp_rw [complete_apply, hc']
  refine ⟨⟨Fintype.card (O × I), L', hcomplete⟩, Fintype.card_prod _ _, ?_⟩
  funext X
  ext i j
  change (∑ k, L' k * X * (L' k)ᴴ) i j = (∑ k, C.kraus k * X * (C.kraus k)ᴴ) i j
  simp_rw [kraus_apply, hc']

/-- Adjoining the Kraus index coherently gives a Stinespring isometry. -/
def dilation (K : S → Matrix O I ℂ) : Matrix (O × S) I ℂ := fun p i => K p.2 p.1 i

omit [Fintype I] [DecidableEq O] in
theorem dilation_isometry (K : S → Matrix O I ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) :
    (dilation K)ᴴ * dilation K = 1 := by
  rw [← hK]
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, dilation,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Use a fixed Kraus index type, even if the original channel at each
classical input uses a different number of Kraus operators. -/
def compact (C : Channel I O) : (O × I) → Matrix O I ℂ := (compress_kraus C.kraus).choose

theorem compact_coeff (C : Channel I O) (a : O) (i : I) (b : O) (j : I) :
    coefficient (compact C) a i b j = coefficient C.kraus a i b j :=
  (compress_kraus C.kraus).choose_spec a i b j

theorem compact_complete (C : Channel I O) : ∑ k, (compact C k)ᴴ * compact C k = 1 := by
  rw [← C.complete]
  ext i j
  simp_rw [complete_apply, compact_coeff]

omit [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] in
theorem product_coefficient {J P : Type} [Fintype J] [Fintype P]
    (K : S → Matrix O I ℂ) (L : T → Matrix P J ℂ)
    (a b : O × P) (i j : I × J) :
    coefficient (fun kl : S × T => Matrix.kronecker (K kl.1) (L kl.2)) a i b j =
      coefficient K a.1 i.1 b.1 j.1 * coefficient L a.2 i.2 b.2 j.2 := by
  rcases a with ⟨a,a'⟩
  rcases b with ⟨b,b'⟩
  rcases i with ⟨i,i'⟩
  rcases j with ⟨j,j'⟩
  simp only [coefficient, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  change (K k a i * L l a' i') * star (K k b j * L l b' j') = _
  rw [star_mul]
  ring

theorem compact_pair_action {J P : Type} [Fintype J] [Fintype P] [DecidableEq J] [DecidableEq P]
    (C : Channel I O) (D : Channel J P) (X : Operator (I × J)) :
    ∑ kl : (O × I) × (P × J), (Matrix.kronecker (compact C kl.1) (compact D kl.2)) *
      X * (Matrix.kronecker (compact C kl.1) (compact D kl.2))ᴴ = C.both D X := by
  let M := fun kl : Fin C.krausCount × Fin D.krausCount => Matrix.kronecker (C.kraus kl.1) (D.kraus kl.2)
  change _ = ∑ k, ∑ l, M (k,l) * X * (M (k,l))ᴴ
  trans ∑ kl, M kl * X * (M kl)ᴴ
  · ext a b
    rw [kraus_apply (fun kl : (O × I) × (P × J) => Matrix.kronecker (compact C kl.1) (compact D kl.2))]
    rw [kraus_apply M]
    simp_rw [M, product_coefficient, compact_coeff]
  · exact Fintype.sum_prod_type _

end
end CDS.Quantum.Complement
