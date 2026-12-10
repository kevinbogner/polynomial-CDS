import CDS.QuantumComplementDilation
import CDS.QuantumPadRegister
import FRouting.HermitianDilation

/-! Continuity of the complementary message channel. The routing project in the
same repository proves the finite-dimensional information--disturbance bound.
Here its spectral norm and reference conventions are transported to the raw
diamond distance used in the CDQS statement. -/

namespace CDS.Quantum.Continuity
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

theorem norm_reindex {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (M : Operator I) : traceNorm (Matrix.reindex e e M) = traceNorm M := by
  let φ := Matrix.reindexStarAlgEquiv ℂ ℂ e
  have hp : 0 ≤ φ (CFC.abs M) := ((CFC.abs_nonneg M).posSemidef.submatrix e.symm).nonneg
  have he : CFC.abs (φ M) = φ (CFC.abs M) := by
    unfold CFC.abs
    apply (CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) hp).mpr
    change φ (CFC.abs M) * φ (CFC.abs M) = star (φ M) * φ M
    rw [← map_mul, CFC.abs_mul_abs, map_mul, map_star]
  change (CFC.abs (φ M)).trace.re = _
  rw [he]
  exact congrArg Complex.re (e.symm.sum_comp (fun i => (CFC.abs M) i i))

private def fromFlat {i r : ℕ} (ρ : FRouting.DensityMatrix (i*r)) : Density (Fin i × Fin r) :=
  ⟨FRouting.productMatrixOfReindexed ρ.val,
    FRouting.posSemidef_productMatrixOfReindexed ρ.posSemidef,
    (FRouting.trace_productMatrixOfReindexed _).trans ρ.trace_eq_one⟩

private theorem amp_matrix {K : Type} [Fintype K] {i o r : ℕ}
    (F : FRouting.FiniteKrausChannel K (Fin i) (Fin o)) (ρ : FRouting.DensityMatrix (i*r)) :
    (F.amplifiedMapDensity r ρ).val =
      FRouting.reindexProductMatrix (withReference F.action (fromFlat ρ).matrix) := by
  rw [FRouting.FiniteKrausChannel.amplifiedMapDensity_val]
  congr 1
  ext ⟨a,s⟩ ⟨b,t⟩
  exact FRouting.FiniteKrausChannel.tensor_identity_action_apply F _ a b s t

private theorem amp_distance {K L : Type} [Fintype K] [Fintype L] {i o r : ℕ}
    (F : FRouting.FiniteKrausChannel K (Fin i) (Fin o))
    (G : FRouting.FiniteKrausChannel L (Fin i) (Fin o)) (ρ : FRouting.DensityMatrix (i*r)) :
    FRouting.densityTraceDistance (F.amplifiedMapDensity r ρ) (G.amplifiedMapDensity r ρ) =
      traceNorm (withReference F.action (fromFlat ρ).matrix -
        withReference G.action (fromFlat ρ).matrix) := by
  rw [FRouting.densityTraceDistance, FRouting.hermitianTraceNorm_eq_trace_abs]
  change traceNorm (_ - _) = _
  rw [amp_matrix, amp_matrix]
  exact norm_reindex finProdFinEquiv (withReference F.action (fromFlat ρ).matrix -
    withReference G.action (fromFlat ρ).matrix)

private theorem withoutReference {I O : Type} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (F G : Operator I → Operator O) {ε : ℝ}
    (h : DiamondBound F G ε) (ρ : Density I) :
    traceNorm (F ρ.matrix - G ρ.matrix) ≤ ε := by
  let e : I × Fin 1 ≃ I := Equiv.prodUnique I (Fin 1)
  let σ : Density (I × Fin 1) := ⟨ρ.matrix.submatrix e e, ρ.positive.submatrix e,
    (e.sum_comp (fun i => ρ.matrix i i)).trans ρ.trace_one⟩
  let d : O × Fin 1 ≃ O := Equiv.prodUnique O (Fin 1)
  have he : withReference F σ.matrix - withReference G σ.matrix =
      Matrix.reindex d.symm d.symm (F ρ.matrix - G ρ.matrix) := rfl
  have hv := h 1 σ
  rwa [he, norm_reindex] at hv

/-- Raw finite-reference diamond closeness implies the full error predicate of
the repository's KSW theorem, including its reference-free clause. -/
theorem to_routing_error {K L : Type} [Fintype K] [Fintype L] {i o : ℕ}
    (F : FRouting.FiniteKrausChannel K (Fin i) (Fin o))
    (G : FRouting.FiniteKrausChannel L (Fin i) (Fin o)) {ε : ℝ}
    (h : DiamondBound F.action G.action ε) :
    FRouting.FiniteKrausChannel.FullDiamondErrorAtMost F G ε := by
  constructor
  · intro ρ
    rw [FRouting.densityTraceDistance, FRouting.hermitianTraceNorm_eq_trace_abs]
    exact withoutReference _ _ h ⟨ρ.val, ρ.posSemidef, ρ.trace_eq_one⟩
  · intro r _ ρ
    rw [amp_distance]
    exact h r (fromFlat ρ)

theorem from_routing_error {K L : Type} [Fintype K] [Fintype L] {i o : ℕ}
    (F : FRouting.FiniteKrausChannel K (Fin i) (Fin o))
    (G : FRouting.FiniteKrausChannel L (Fin i) (Fin o)) {ε : ℝ}
    (h : FRouting.FiniteKrausChannel.FullDiamondErrorAtMost F G ε) :
    DiamondBound F.action G.action ε := by
  intro r ρ
  have hr : 0 < r := by
    by_contra! hz
    obtain rfl : r = 0 := by omega
    simpa [Matrix.trace] using ρ.trace_one
  let σ := FRouting.densityOfProductMatrix ρ.matrix ρ.positive ρ.trace_one
  have hσ : (fromFlat σ).matrix = ρ.matrix :=
    FRouting.productMatrixOfReindexed_reindexProductMatrix _
  have hb := h.2 r hr σ
  rwa [amp_distance, hσ] at hb

/-- For an isometry on a qubit, recovery with raw diamond error `ε`
from its second register makes its first register `2 √ε`-private. -/
theorem complementary_privacy {a b : ℕ} (V : Matrix (Fin b × Fin a) Qubit ℂ)
    (hV : Vᴴ * V = 1) (D : Channel (Fin a) Qubit) (ε : ℝ) (hε : 0 ≤ ε)
    (hc : DiamondBound (fun X =>
      D.action (fun i j => ∑ s : Fin b, (V * X * Vᴴ) (s,i) (s,j))) id ε) :
    ∃ σ : Density (Fin b), DiamondBound
      (fun X : Operator Qubit => fun i j => ∑ s : Fin a, (V * X * Vᴴ) (i,s) (j,s))
      (replace σ) (2 * Real.sqrt ε) := by
  let RD : FRouting.FiniteKrausChannel (Fin D.krausCount) (Fin a) Qubit :=
    ⟨D.kraus, D.complete⟩
  let Vchan := FRouting.FiniteKrausChannel.ofIsometry V hV
  let C := RD.comp ((FRouting.FiniteKrausChannel.reindex (Equiv.refl (Fin a))).comp
    ((FRouting.FiniteKrausChannel.discardFirst (Fin b) (Fin a)).comp Vchan))
  let J := (FRouting.FiniteKrausChannel.identity :
    FRouting.FiniteKrausChannel (Fin 1) Qubit Qubit)
  have heC : ⇑C.action = fun X =>
      D.action (fun i j => ∑ s : Fin b, (V * X * Vᴴ) (s,i) (s,j)) := by
    funext X
    simp only [C, Vchan, FRouting.FiniteKrausChannel.comp_action,
      FRouting.FiniteKrausChannel.reindex_action, FRouting.FiniteKrausChannel.discardFirst_action,
      FRouting.FiniteKrausChannel.ofIsometry_action]
    rw [FRouting.FiniteKrausChannel.action_apply]
    rfl
  have heJ : ⇑J.action = id := funext FRouting.FiniteKrausChannel.identity_action
  have hfull := to_routing_error C J (by rw [heC, heJ]; exact hc)
  obtain ⟨τ, hτ⟩ := FRouting.kswSchrodingerDiamond
    (Equiv.refl (Fin a)) (Equiv.refl (Fin b)) V hV RD ε hε hfull
  let σ : Density (Fin b) := ⟨τ.val, τ.posSemidef, τ.trace_eq_one⟩
  refine ⟨σ, ?_⟩
  have h := from_routing_error _ _ hτ
  have hm : ⇑((FRouting.FiniteKrausChannel.reindex (Equiv.refl (Fin b))).comp
      ((FRouting.FiniteKrausChannel.discardSecond (Fin b) (Fin a)).comp
        (FRouting.FiniteKrausChannel.ofIsometry V hV))).action =
      fun X i j => ∑ s : Fin a, (V * X * Vᴴ) (i,s) (j,s) := by
    funext X
    simp only [FRouting.FiniteKrausChannel.comp_action,
      FRouting.FiniteKrausChannel.reindex_action, FRouting.FiniteKrausChannel.discardSecond_action,
      FRouting.FiniteKrausChannel.ofIsometry_action]
    rfl
  have hr : ⇑(FRouting.FiniteKrausChannel.constant (n := 2) τ).action = replace σ :=
    funext (FRouting.FiniteKrausChannel.constant_action τ)
  rwa [hm, hr] at h

/-- Relabel the outgoing basis while keeping every reference register fixed. -/
theorem rebase_bound {I O O' : Type} [Fintype I] [Fintype O] [DecidableEq O]
    [Fintype O'] [DecidableEq O'] (e : O' ≃ O) {F G : Operator I → Operator O} {ε : ℝ}
    (h : DiamondBound F G ε) :
    DiamondBound (fun X => (F X).submatrix e e) (fun X => (G X).submatrix e e) ε := by
  intro r ρ
  let d := e.prodCongr (Equiv.refl (Fin r))
  have he : withReference (fun X => (F X).submatrix e e) ρ.matrix -
      withReference (fun X => (G X).submatrix e e) ρ.matrix =
      Matrix.reindex d.symm d.symm (withReference F ρ.matrix - withReference G ρ.matrix) := rfl
  rw [he, norm_reindex]
  exact h r ρ

/-- KSW in the Kraus presentation used by the simultaneous local encoders.
The output and the Kraus index can have any finite basis. -/
theorem kraus_privacy {E O : Type} [Fintype E] [DecidableEq E] [Fintype O] [DecidableEq O]
    (K : E → Matrix O Qubit ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1)
    (D : Channel O Qubit) (ε : ℝ) (hε : 0 ≤ ε)
    (hc : DiamondBound (fun X => D.action (∑ k, K k * X * (K k)ᴴ)) id ε) :
    ∃ σ : Density E, DiamondBound (Complement.environment K) (replace σ) (2 * Real.sqrt ε) := by
  let e := (Fintype.equivFin E).symm
  let o := (Fintype.equivFin O).symm
  let V : Matrix (Fin (Fintype.card E) × Fin (Fintype.card O)) Qubit ℂ :=
    fun p i => K (e p.1) (o p.2) i
  have hv : Vᴴ * V = 1 := by
    rw [← hK]
    ext i j
    rw [Matrix.sum_apply, Matrix.mul_apply]
    change (∑ p : Fin (Fintype.card E) × Fin (Fintype.card O),
      star (K (e p.1) (o p.2) i) * K (e p.1) (o p.2) j) = _
    rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hsum (k : E) := o.sum_comp (fun t => star (K k t i) * K k t j)
    simp_rw [hsum]
    exact e.sum_comp (fun k => ∑ t, star (K k t i) * K k t j)
  let d := Pad.rebase o (Equiv.refl Qubit) D
  have hfirst (X : Operator Qubit) :
      (fun i j => ∑ s, (V * X * Vᴴ) (s,i) (s,j)) =
      (∑ k : E, K k * X * (K k)ᴴ).submatrix o o := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, V]
    exact e.sum_comp (fun k => ∑ b, (∑ a, K k (o i) a * X a b) * star (K k (o j) b))
  have hD : (fun X : Operator Qubit => d.action (fun i j => ∑ s, (V * X * Vᴴ) (s,i) (s,j))) =
      fun X => D.action (∑ k, K k * X * (K k)ᴴ) := by
    funext X
    rw [hfirst, Pad.rebase_action]
    rfl
  obtain ⟨τ,hτ⟩ := complementary_privacy V hv d ε hε (by rwa [hD])
  let σ := Pad.rebaseDensity e.symm τ
  refine ⟨σ, ?_⟩
  have h := rebase_bound e.symm hτ
  have hg : (fun X : Operator Qubit => Matrix.submatrix (fun i j => ∑ t,
      (V * X * Vᴴ) (i,t) (j,t)) e.symm e.symm) =
      Complement.environment K := by
    funext X i j
    change (∑ t, (V * X * Vᴴ) (e.symm i,t) (e.symm j,t)) = (K i * X * (K j)ᴴ).trace
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [V, Equiv.apply_symm_apply]
    exact o.sum_comp (fun t => ∑ b, (∑ a, K i t a * X a b) * star (K j t b))
  have hs : (fun X : Operator Qubit => (replace τ X).submatrix e.symm e.symm) = replace σ := rfl
  rwa [hg, hs] at h


end
end CDS.Quantum.Continuity
