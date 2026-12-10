import FRouting.CompatibleProductRank
import FRouting.PSDTrace

/-!
# Product whitening and compatible expansions

This file isolates the algebraic core of the paper's preconditioned
compatibility lemma.  It deliberately assumes the support and channel facts
that precede whitening: no CPTP or Kraus formalism is introduced here.

A compatible sum of `|K|` Kronecker products stays compatible after
two-sided whitening by a product matrix.  A subsequent subtraction of one
Kronecker product replaces `K` by `Option K`, hence adds exactly one expansion
index.  Specializing `K` to `Fin d × Fin d` gives the paper's `d^2` terms for
`D` and `d^2 + 1` terms for `C`.
-/

namespace FRouting

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

universe uX uY uI uJ uK

variable {X : Type uX} {Y : Type uY}
variable {I : Type uI} {J : Type uJ}
variable [Fintype I] [Fintype J]

/-- Two-sided whitening by the product matrix `Wˣ x ⊗ Wʸ y`.  In the paper,
the two factors are the Moore--Penrose inverse square roots of the two
marginals, restricted to their supports. -/
noncomputable def productWhitening
    (WX : X → Matrix I I ℂ) (WY : Y → Matrix J J ℂ)
    (O : X → Y → Matrix (I × J) (I × J) ℂ) :
    X → Y → Matrix (I × J) (I × J) ℂ :=
  fun x y ↦ (WX x ⊗ₖ WY y) * O x y * (WX x ⊗ₖ WY y)

/-- Product whitening preserves the same finite compatible-product index
type, and therefore causes no increase in product length. -/
noncomputable def CompatibleProductExpansion.productWhitening
    {K : Type uK} [Fintype K]
    {O : X → Y → Matrix (I × J) (I × J) ℂ}
    (e : CompatibleProductExpansion K O)
    (WX : X → Matrix I I ℂ) (WY : Y → Matrix J J ℂ) :
    CompatibleProductExpansion K (productWhitening WX WY O) where
  left x k := WX x * e.left x k * WX x
  right k y := WY y * e.right k y * WY y
  eq_sum x y := by
    unfold FRouting.productWhitening
    rw [e.eq_sum x y]
    simp_rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_assoc]

/-- Add one distinguished negative Kronecker term to a compatible expansion.
The old indices are `some k`; `none` is the new subtraction term. -/
noncomputable def CompatibleProductExpansion.subProduct
    {K : Type uK} [Fintype K]
    {O : X → Y → Matrix (I × J) (I × J) ℂ}
    (e : CompatibleProductExpansion K O)
    (PX : X → Matrix I I ℂ) (PY : Y → Matrix J J ℂ) :
    CompatibleProductExpansion (Option K)
      (fun x y ↦ O x y - PX x ⊗ₖ PY y) where
  left x
    | none => -PX x
    | some k => e.left x k
  right
    | none, y => PY y
    | some k, y => e.right k y
  eq_sum x y := by
    rw [Fintype.sum_option, e.eq_sum x y]
    have hneg : (-PX x) ⊗ₖ PY y = -(PX x ⊗ₖ PY y) := by
      simpa using (Matrix.smul_kronecker (-1 : ℂ) (PX x) (PY y))
    rw [hneg]
    abel

/-- The Schmidt-pair index used by the compatible output expansion. -/
abbrev SchmidtPair (d : ℕ) := Fin d × Fin d

theorem card_schmidtPair (d : ℕ) : Fintype.card (SchmidtPair d) = d ^ 2 := by
  simp only [SchmidtPair, Fintype.card_prod, Fintype.card_fin]
  exact (pow_two d).symm

theorem card_option_schmidtPair (d : ℕ) :
    Fintype.card (Option (SchmidtPair d)) = d ^ 2 + 1 := by
  rw [Fintype.card_option, card_schmidtPair]

/-- Abstract, paper-faithful preconditioned compatibility.  The two raw
families are assumed to have the channel-derived Schmidt-pair expansions.
Product whitening leaves both at exactly the same index cardinality.  The
centered family then gains precisely the one product subtraction index.

The first returned witness is the paper's `D` expansion; the second is the
paper's `C` expansion after its scalar coefficients have been absorbed into
the supplied raw terms and subtraction factors. -/
theorem whitened_compatibility
    (d : ℕ)
    (WX : X → Matrix I I ℂ) (WY : Y → Matrix J J ℂ)
    (rawD rawT : X → Y → Matrix (I × J) (I × J) ℂ)
    (PX : X → Matrix I I ℂ) (PY : Y → Matrix J J ℂ)
    (eD : CompatibleProductExpansion (SchmidtPair d) rawD)
    (eT : CompatibleProductExpansion (SchmidtPair d) rawT) :
    (∃ _ : CompatibleProductExpansion (SchmidtPair d)
          (productWhitening WX WY rawD),
        Fintype.card (SchmidtPair d) = d ^ 2) ∧
      (∃ _ : CompatibleProductExpansion (Option (SchmidtPair d))
          (fun x y ↦ productWhitening WX WY rawT x y - PX x ⊗ₖ PY y),
        Fintype.card (Option (SchmidtPair d)) = d ^ 2 + 1) := by
  refine ⟨⟨eD.productWhitening WX WY, card_schmidtPair d⟩, ?_⟩
  exact ⟨(eT.productWhitening WX WY).subProduct PX PY,
    card_option_schmidtPair d⟩

/-- A Hermitian matrix in the full-space Loewner interval `[-k I, k I]`
has induced operator norm at most `k`. -/
theorem l2_opNorm_le_of_two_sided_loewner
    {N : Type*} [Fintype N] [DecidableEq N]
    (T : Matrix N N ℂ) (k : ℝ) (hk : 0 ≤ k) (hT : T.IsHermitian)
    (hupper : (k • (1 : Matrix N N ℂ) - T).PosSemidef)
    (hlower : (k • (1 : Matrix N N ℂ) + T).PosSemidef) :
    ‖T‖ ≤ k := by
  let v : N → N → ℂ := fun i ↦ ⇑(hT.eigenvectorBasis i)
  have hv (i : N) : star (v i) ⬝ᵥ v i = 1 := by
    change star (⇑(hT.eigenvectorBasis i) : N → ℂ) ⬝ᵥ
      (⇑(hT.eigenvectorBasis i) : N → ℂ) = 1
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K,
      hT.eigenvectorBasis.orthonormal.1 i]
    simp
  have hupperEig (i : N) : hT.eigenvalues i ≤ k := by
    have hnonneg := hupper.dotProduct_mulVec_nonneg (v i)
    have hre := (Complex.nonneg_iff.mp hnonneg).1
    have hTquad : (star (v i) ⬝ᵥ (T *ᵥ v i)).re = hT.eigenvalues i := by
      exact (hT.eigenvalues_eq i).symm
    have hIquad :
        (star (v i) ⬝ᵥ ((k • (1 : Matrix N N ℂ)) *ᵥ v i)).re = k := by
      simp [Matrix.smul_mulVec, hv i]
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hIquad, hTquad] at hre
    linarith
  have hlowerEig (i : N) : -k ≤ hT.eigenvalues i := by
    have hnonneg := hlower.dotProduct_mulVec_nonneg (v i)
    have hre := (Complex.nonneg_iff.mp hnonneg).1
    have hTquad : (star (v i) ⬝ᵥ (T *ᵥ v i)).re = hT.eigenvalues i := by
      exact (hT.eigenvalues_eq i).symm
    have hIquad :
        (star (v i) ⬝ᵥ ((k • (1 : Matrix N N ℂ)) *ᵥ v i)).re = k := by
      simp [Matrix.smul_mulVec, hv i]
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, hIquad, hTquad] at hre
    linarith
  let U := hT.eigenvectorUnitary
  let eig : N → ℂ := fun i ↦ (hT.eigenvalues i : ℂ)
  have hspec : T =
      (U : Matrix N N ℂ) * Matrix.diagonal eig * star (U : Matrix N N ℂ) := by
    simpa [U, eig, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hT.spectral_theorem
  calc
    ‖T‖ = ‖(U : Matrix N N ℂ) * Matrix.diagonal eig * star (U : Matrix N N ℂ)‖ :=
      congrArg norm hspec
    _ = ‖(U : Matrix N N ℂ) * Matrix.diagonal eig‖ :=
      CStarRing.norm_mul_coe_unitary _ (star U)
    _ = ‖Matrix.diagonal eig‖ := CStarRing.norm_coe_unitary_mul U _
    _ = ‖eig‖ := Matrix.l2_opNorm_diagonal eig
    _ ≤ k := (pi_norm_le_iff_of_nonneg hk).mpr fun i ↦ by
      rw [show ‖eig i‖ = |hT.eigenvalues i| by simp [eig]]
      exact abs_le.mpr ⟨hlowerEig i, hupperEig i⟩

/-- A two-sided Loewner sandwich by `k P` on an explicitly supplied support
implies the same operator-norm bound.  The sole support fact used here is that
the complementary subspace is positive, as it is for an orthogonal support
projection. -/
theorem l2_opNorm_le_of_support_loewner
    {N : Type*} [Fintype N] [DecidableEq N]
    (T P : Matrix N N ℂ) (k : ℝ) (hk : 0 ≤ k) (hT : T.IsHermitian)
    (hPcompl : ((1 : Matrix N N ℂ) - P).PosSemidef)
    (hupper : (k • P - T).PosSemidef)
    (hlower : (k • P + T).PosSemidef) :
    ‖T‖ ≤ k := by
  have houtside : (k • ((1 : Matrix N N ℂ) - P)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (smul_nonneg hk hPcompl.nonneg)
  have hupperFull : (k • (1 : Matrix N N ℂ) - T).PosSemidef := by
    convert hupper.add houtside using 1
    module
  have hlowerFull : (k • (1 : Matrix N N ℂ) + T).PosSemidef := by
    convert hlower.add houtside using 1
    module
  exact l2_opNorm_le_of_two_sided_loewner T k hk hT hupperFull hlowerFull

/-- Asymmetric support sandwich version.  If
`lower P ≼ T ≼ upper P` and both endpoints lie in `[-k,k]`, then
`‖T‖ ≤ k`.  This is the form consumed by the paper's bounds
`(a-1)P ≼ C ≼ (b-1)P`. -/
theorem l2_opNorm_le_of_asymmetric_support_loewner
    {N : Type*} [Fintype N] [DecidableEq N]
    (T P : Matrix N N ℂ) (lower upper k : ℝ)
    (hk : 0 ≤ k) (hlowerK : -k ≤ lower) (hupperK : upper ≤ k)
    (hT : T.IsHermitian) (hP : P.PosSemidef)
    (hPcompl : ((1 : Matrix N N ℂ) - P).PosSemidef)
    (hlower : (T - lower • P).PosSemidef)
    (hupper : (upper • P - T).PosSemidef) :
    ‖T‖ ≤ k := by
  have hku : 0 ≤ k - upper := sub_nonneg.mpr hupperK
  have hkl : 0 ≤ k + lower := by linarith
  have hupperRest : ((k - upper) • P).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (smul_nonneg hku hP.nonneg)
  have hlowerRest : ((k + lower) • P).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (smul_nonneg hkl hP.nonneg)
  have hupperSym : (k • P - T).PosSemidef := by
    convert hupper.add hupperRest using 1
    module
  have hlowerSym : (k • P + T).PosSemidef := by
    convert hlower.add hlowerRest using 1
    module
  exact l2_opNorm_le_of_support_loewner T P k hk hT hPcompl hupperSym hlowerSym

/-- Direct `d^2` specialization of the support sandwich used for the paper's
preconditioned difference `D`. -/
theorem l2_opNorm_le_d_sq_of_support_loewner
    {N : Type*} [Fintype N] [DecidableEq N]
    (d : ℕ) (T P : Matrix N N ℂ) (hT : T.IsHermitian)
    (hPcompl : ((1 : Matrix N N ℂ) - P).PosSemidef)
    (hupper : (((d : ℝ) ^ 2) • P - T).PosSemidef)
    (hlower : (((d : ℝ) ^ 2) • P + T).PosSemidef) :
    ‖T‖ ≤ (d : ℝ) ^ 2 := by
  exact l2_opNorm_le_of_support_loewner T P ((d : ℝ) ^ 2)
    (sq_nonneg (d : ℝ)) hT hPcompl hupper hlower

/-- Family-level norm conclusion matching the paper's `C,D` use.  All
support and Loewner facts are explicit hypotheses: `C` may have the
asymmetric interval `[lower P, upper P]`, while `D` uses the symmetric
`d^2 P` interval. -/
theorem preconditioned_CD_norm_bounds_of_loewner
    [DecidableEq I] [DecidableEq J]
    (d : ℕ)
    (C D P : X → Y → Matrix (I × J) (I × J) ℂ)
    (lower upper : ℝ)
    (hlowerK : -((d : ℝ) ^ 2) ≤ lower)
    (hupperK : upper ≤ (d : ℝ) ^ 2)
    (hP : ∀ x y, (P x y).PosSemidef)
    (hPcompl : ∀ x y,
      ((1 : Matrix (I × J) (I × J) ℂ) - P x y).PosSemidef)
    (hC : ∀ x y, (C x y).IsHermitian)
    (hClower : ∀ x y, (C x y - lower • P x y).PosSemidef)
    (hCupper : ∀ x y, (upper • P x y - C x y).PosSemidef)
    (hD : ∀ x y, (D x y).IsHermitian)
    (hDupper : ∀ x y, (((d : ℝ) ^ 2) • P x y - D x y).PosSemidef)
    (hDlower : ∀ x y, (((d : ℝ) ^ 2) • P x y + D x y).PosSemidef) :
    (∀ x y, ‖C x y‖ ≤ (d : ℝ) ^ 2) ∧
      ∀ x y, ‖D x y‖ ≤ (d : ℝ) ^ 2 := by
  constructor
  · intro x y
    exact l2_opNorm_le_of_asymmetric_support_loewner
      (C x y) (P x y) lower upper ((d : ℝ) ^ 2)
      (sq_nonneg (d : ℝ)) hlowerK hupperK (hC x y) (hP x y)
      (hPcompl x y) (hClower x y) (hCupper x y)
  · intro x y
    exact l2_opNorm_le_d_sq_of_support_loewner d (D x y) (P x y)
      (hD x y) (hPcompl x y) (hDupper x y) (hDlower x y)

end FRouting
