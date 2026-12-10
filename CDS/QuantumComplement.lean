module

public import Statement

@[expose] public section

/-! The two marginals of a Stinespring isometry written as Kraus slices.
A constant environment is equivalent to scalar products of pairs of slices
(the full-input Knill–Laflamme condition). Orthogonal isometries admit an
explicit recovery channel, including on the unused output subspace. -/

namespace CDS.Quantum.Complement

open Matrix
open scoped BigOperators ComplexOrder

noncomputable section

variable {I O E : Type} [Fintype I] [Fintype O] [Fintype E]
variable [DecidableEq I] [DecidableEq O] [DecidableEq E]

/-- Retaining the environment keeps the inner products between all pairs of Kraus branches. -/
def environment (K : E → Matrix O I ℂ) (X : Matrix I I ℂ) : Matrix E E ℂ :=
  fun i j => (K i * X * (K j)ᴴ).trace

omit [Fintype E] [DecidableEq O] [DecidableEq E] in
/-- An environment leaks no information precisely when all pairwise Kraus products
are scalar on the input. This identity holds on all matrices, including off-diagonals. -/
theorem constant_iff_scalar_products (K : E → Matrix O I ℂ) (σ : Matrix E E ℂ) :
    (∀ X, environment K X = X.trace • σ) ↔
      ∀ i j, (K j)ᴴ * K i = σ i j • (1 : Matrix I I ℂ) := by
  constructor
  · intro h i j
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro X
    have H := congrFun (congrFun (h X) i) j
    change (K i * X * (K j)ᴴ).trace = X.trace * σ i j at H
    rw [Matrix.trace_mul_cycle] at H
    simpa [Matrix.smul_mul, mul_comm] using H
  · intro h X
    ext i j
    change (K i * X * (K j)ᴴ).trace = X.trace * σ i j
    rw [Matrix.trace_mul_cycle, h, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
    exact mul_comm _ _

section Orthogonal

variable (U : E → Matrix O I ℂ)
variable (ortho : ∀ i j, (U i)ᴴ * U j = if i = j then 1 else 0)

def rangeProjection : Matrix O O ℂ := ∑ i, U i * (U i)ᴴ

omit [DecidableEq O] in
include ortho in
private theorem projection_mul (i : E) : rangeProjection U * U i = U i := by
  classical
  unfold rangeProjection
  rw [Matrix.sum_mul]
  simp_rw [Matrix.mul_assoc, ortho]
  rw [Finset.sum_eq_single i] <;> simp_all

omit [Fintype O] [DecidableEq I] [DecidableEq O] [DecidableEq E] in
private theorem projection_star : (rangeProjection U)ᴴ = rangeProjection U := by
  simp [rangeProjection, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]

omit [DecidableEq O] in
include ortho in
private theorem projection_sq : rangeProjection U * rangeProjection U = rangeProjection U := by
  conv_lhs => rhs; unfold rangeProjection
  rw [Matrix.mul_sum]
  simp_rw [← Matrix.mul_assoc, projection_mul U ortho]
  rfl

/-- On each occupied subspace use its inverse isometry. The remaining
Kraus operators return a fixed input basis state on the orthogonal complement. -/
def recoveryKraus (i₀ : I) : E ⊕ O → Matrix I O ℂ
  | .inl j => (U j)ᴴ
  | .inr j => Matrix.single i₀ j (1 : ℂ) * (1 - rangeProjection U)

include ortho in
theorem recovery_complete (i₀ : I) :
    ∑ k, (recoveryKraus U i₀ k)ᴴ * recoveryKraus U i₀ k = 1 := by
  classical
  rw [Fintype.sum_sum_type]
  simp only [recoveryKraus, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, projection_star,
    Matrix.conjTranspose_single, star_one]
  change rangeProjection U + _ = _
  have hx (j : O) : ((1 - rangeProjection U) * Matrix.single j i₀ (1 : ℂ)) *
        (Matrix.single i₀ j (1 : ℂ) * (1 - rangeProjection U)) =
      (1 - rangeProjection U) * Matrix.single j j (1 : ℂ) * (1 - rangeProjection U) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.single j i₀ (1 : ℂ)), Matrix.single_mul_single_same]
    simp [Matrix.mul_assoc]
  simp_rw [hx]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.sum_single_one, Matrix.mul_one,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, projection_sq U ortho]
  abel

include ortho in
theorem recovery_on_branch (i₀ : I) (i : E) (X : Matrix I I ℂ) :
    ∑ k, recoveryKraus U i₀ k * (U i * X * (U i)ᴴ) * (recoveryKraus U i₀ k)ᴴ = X := by
  classical
  have hzero (j : O) : recoveryKraus U i₀ (.inr j) * U i = 0 := by
    simp [recoveryKraus, Matrix.mul_assoc, Matrix.sub_mul, projection_mul U ortho]
  have term (k : E ⊕ O) :
      recoveryKraus U i₀ k * (U i * X * (U i)ᴴ) * (recoveryKraus U i₀ k)ᴴ =
      (recoveryKraus U i₀ k * U i) * X * (recoveryKraus U i₀ k * U i)ᴴ := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [term]
  rw [Fintype.sum_sum_type]
  simp only [hzero, Matrix.zero_mul, Finset.sum_const_zero, add_zero]
  simp only [recoveryKraus, ortho]
  simp [ite_mul, apply_ite]

def recovery (h : ∀ i j, (U i)ᴴ * U j = if i = j then 1 else 0) (i₀ : I) : Channel O I where
  krausCount := Fintype.card (E ⊕ O)
  kraus k := recoveryKraus U i₀ ((Fintype.equivFin (E ⊕ O)).symm k)
  complete := by
    exact ((Fintype.equivFin (E ⊕ O)).symm.sum_comp
      (fun j => (recoveryKraus U i₀ j)ᴴ * recoveryKraus U i₀ j)).trans (recovery_complete U h i₀)

include ortho in
theorem recovery_mixture (i₀ : I) (p : E → ℂ) (hp : ∑ j, p j = 1) (X : Matrix I I ℂ) :
    (recovery U ortho i₀).action (∑ j, p j • (U j * X * (U j)ᴴ)) = X := by
  classical
  unfold Channel.action
  change (∑ k : Fin (Fintype.card (E ⊕ O)), recoveryKraus U i₀ ((Fintype.equivFin _).symm k) *
    _ * (recoveryKraus U i₀ ((Fintype.equivFin _).symm k))ᴴ) = X
  rw [(Fintype.equivFin (E ⊕ O)).symm.sum_comp
    (fun k => recoveryKraus U i₀ k * (∑ j, p j • (U j * X * (U j)ᴴ)) * (recoveryKraus U i₀ k)ᴴ)]
  simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, recovery_on_branch U ortho]
  rw [← Finset.sum_smul, hp, one_smul]

end Orthogonal
/-- Unitary mixing of a Kraus family changes the basis of its environment. -/
def mix (K : E → Matrix O I ℂ) (W : Matrix E E ℂ) (i : E) : Matrix O I ℂ :=
  ∑ j, W j i • K j

omit [Fintype I] [DecidableEq O] [DecidableEq E] in
theorem mix_gram (K : E → Matrix O I ℂ) (W H : Matrix E E ℂ)
    (h : ∀ i j, (K i)ᴴ * K j = H i j • (1 : Matrix I I ℂ)) (i j : E) :
    (mix K W i)ᴴ * mix K W j = (Wᴴ * (H * W)) i j • (1 : Matrix I I ℂ) := by
  unfold mix
  simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_smul]
  congr 1
  funext a
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  ring

omit [Fintype O] [DecidableEq I] [DecidableEq O] in
theorem mix_action (K : E → Matrix O I ℂ) (W : Matrix E E ℂ) (hW : W * Wᴴ = 1)
    (X : Matrix I I ℂ) :
    ∑ i, mix K W i * X * (mix K W i)ᴴ = ∑ i, K i * X * (K i)ᴴ := by
  classical
  have coeff (a b : E) : (∑ i, W a i * star (W b i)) = if a = b then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun hW a) b
  unfold mix
  simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, coeff]
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Normalize the nonzero diagonal Kraus branches and recover with their
orthogonal inverse isometries. Zero eigenvalues contribute the zero branch. -/
theorem recover_diagonal (K : E → Matrix O I ℂ) (i₀ : I) (p : E → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hg : ∀ i j, (K i)ᴴ * K j =
      (if i = j then (p i : ℂ) else 0) • (1 : Matrix I I ℂ)) :
    ∃ D : Channel O I, ∀ X, D.action (∑ i, K i * X * (K i)ᴴ) = X := by
  classical
  let S := {i : E // p i ≠ 0}
  let a (i : S) : ℂ := Real.sqrt (p i.val)
  have hapos (i : S) : a i ≠ 0 := by
    dsimp [a]
    exact_mod_cast (Real.sqrt_pos.mpr (lt_of_le_of_ne (hp i) i.property.symm)).ne'
  have ha (i : S) : a i * a i = p i.val := by
    dsimp [a]
    exact_mod_cast Real.mul_self_sqrt (hp i)
  have hstar (i : S) : star (a i) = a i := Complex.conj_ofReal _
  let U (i : S) := (a i)⁻¹ • K i.val
  have ortho (i j : S) : (U i)ᴴ * U j = if i = j then 1 else 0 := by
    simp only [U, Matrix.conjTranspose_smul, star_inv₀, hstar, Matrix.smul_mul,
      Matrix.mul_smul, hg, smul_smul]
    by_cases hij : i = j
    · subst j
      simp only [ite_true, ← ha i, inv_mul_cancel_left₀ (hapos i),
        inv_mul_cancel₀ (hapos i), one_smul]
    · have hval : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      simp [hij, hval]
  refine ⟨recovery U ortho i₀, fun X => ?_⟩
  have hk0 (i : E) (hi : p i = 0) : K i = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    simp [hg, hi]
  have sum_support {A : Type} [AddCommMonoid A] (F : E → A) (hF : ∀ i, p i = 0 → F i = 0) :
      ∑ i : S, F i.val = ∑ i, F i := by
    have hz : ∑ i : {i : E // ¬ p i ≠ 0}, F i.val = 0 :=
      Finset.sum_eq_zero (fun i _ => hF i (not_ne_iff.mp i.property))
    simpa only [hz, add_zero] using Fintype.sum_subtype_add_sum_subtype (fun i => p i ≠ 0) F
  have hs' : ∑ i : S, (p i.val : ℂ) = 1 := by
    calc
      _ = ∑ i, (p i : ℂ) := sum_support _ (by intro i hi; simp [hi])
      _ = 1 := by exact_mod_cast hs
  have scale (i : S) : K i.val = a i • U i := by
    simp [U, smul_smul, hapos]
  have H (i : S) : K i.val * X * (K i.val)ᴴ = (p i.val : ℂ) • (U i * X * (U i)ᴴ) := by
    rw [scale]
    simp [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hstar, ha]
  rw [← sum_support (fun i => K i * X * (K i)ᴴ) (by intro i hi; simp [hk0 i hi])]
  simp_rw [H]
  exact recovery_mixture U ortho i₀ _ hs' X

/-- Exact recovery from a channel whose complementary channel is constant.
The decoder is a trace-preserving Kraus channel on the entire output space. -/
theorem recover_of_constant_environment (K : E → Matrix O I ℂ) (i₀ : I) (σ : Density E)
    (h : ∀ X, environment K X = X.trace • σ.matrix) :
    ∃ D : Channel O I, ∀ X, D.action (∑ j, K j * X * (K j)ᴴ) = X := by
  classical
  let H := σ.matrixᵀ
  have hH : H.PosSemidef := σ.positive.transpose
  let W : Matrix E E ℂ := hH.1.eigenvectorUnitary
  have hW : W * Wᴴ = 1 := Unitary.coe_mul_star_self _
  let p := hH.1.eigenvalues
  have hs : ∑ i, p i = 1 := by
    have e := hH.1.trace_eq_sum_eigenvalues
    rw [show H.trace = 1 by simpa [H] using σ.trace_one] at e
    simpa [p, Complex.re_sum] using congrArg Complex.re e.symm
  have hd : Wᴴ * (H * W) = diagonal (fun i => (p i : ℂ)) := by
    simpa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, W, p,
      Function.comp_def, Matrix.mul_assoc] using hH.1.conjStarAlgAut_star_eigenvectorUnitary
  have hg (i j : E) : (K i)ᴴ * K j = H i j • (1 : Matrix I I ℂ) :=
    (constant_iff_scalar_products K σ.matrix).mp h j i
  have hdiag (i j : E) : (mix K W i)ᴴ * mix K W j =
      (if i = j then (p i : ℂ) else 0) • (1 : Matrix I I ℂ) := by
    rw [mix_gram K W H hg, hd, Matrix.diagonal_apply]
  obtain ⟨D, hD⟩ := recover_diagonal (mix K W) i₀ p hH.eigenvalues_nonneg hs hdiag
  exact ⟨D, fun X => (mix_action K W hW X) ▸ hD X⟩

/-- The Kraus slices after interchanging the environment and output registers. -/
def swap (K : E → Matrix O I ℂ) (o : O) : Matrix E I ℂ := fun e i => K e o i

omit [Fintype O] [DecidableEq I] [DecidableEq O] [DecidableEq E] in
theorem environment_swap (K : E → Matrix O I ℂ) (X : Matrix I I ℂ) :
    environment (swap K) X = ∑ j, K j * X * (K j)ᴴ := by
  ext a b
  simp [environment, swap, Matrix.sum_apply, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply]

omit [Fintype E] [DecidableEq I] [DecidableEq O] [DecidableEq E] in
theorem sum_swap (K : E → Matrix O I ℂ) (X : Matrix I I ℂ) :
    ∑ j, swap K j * X * (swap K j)ᴴ = environment K X := by
  exact (environment_swap (swap K) X).symm

/-- If the transmitted state is exactly constant, the original qubit
can be recovered from the complementary register, for arbitrary inputs and references. -/
theorem complementary_recovery (C : Channel I O) (i₀ : I) (σ : Density O)
    (h : C.action = replace σ) :
    ∃ D : Channel (Fin C.krausCount) I,
      ∀ X, D.action (environment C.kraus X) = X := by
  obtain ⟨D, hD⟩ := recover_of_constant_environment (swap C.kraus) i₀ σ (fun X => by
    rw [environment_swap]
    exact congrFun h X)
  exact ⟨D, fun X => (sum_swap C.kraus X) ▸ hD X⟩

end
end CDS.Quantum.Complement
