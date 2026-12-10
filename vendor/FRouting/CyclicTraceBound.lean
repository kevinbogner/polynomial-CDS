import FRouting.MatrixPower

/-!
# Dimension-free bounds for cyclic trace features

This file proves the elementary extreme-point estimate needed at the boundary
of the proposed multivariable three-lines argument.  All matrix norms in this
file are the `ℓ²` induced operator norm from Mathlib's
`Matrix.Norms.L2Operator` scope.
-/

namespace FRouting

open Matrix Complex ComplexOrder
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- Every matrix entry is bounded by the induced `ℓ²` operator norm. -/
theorem norm_entry_le_l2_opNorm (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ (Fin n) := PiLp.single 2 j (1 : ℂ)
  calc
    ‖A i j‖ = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A e i‖ := by
      simp [e]
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A e‖ :=
      PiLp.norm_apply_le _ _
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A‖ * ‖e‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖A‖ := by simp [Matrix.cstar_norm_def, e]

/-- A nonnegative diagonal weight has trace pairing bounded by its total mass
times the operator norm.  This is the diagonal form of the state estimate. -/
theorem norm_trace_diagonal_mul_le (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    ‖(Matrix.diagonal (fun i => (w i : ℂ)) * B).trace‖ ≤
      (∑ i, w i) * ‖B‖ := by
  rw [Matrix.trace]
  calc
    _ ≤ ∑ i, ‖(Matrix.diagonal (fun i => (w i : ℂ)) * B) i i‖ :=
      norm_sum_le _ _
    _ = ∑ i, w i * ‖B i i‖ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [Matrix.mul_apply, Matrix.diagonal, hw i]
    _ ≤ ∑ i, w i * ‖B‖ := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (norm_entry_le_l2_opNorm B i i) (hw i)
    _ = (∑ i, w i) * ‖B‖ := by rw [Finset.sum_mul]

/-- Unitary conjugation preserves the induced `ℓ²` operator norm. -/
theorem l2_opNorm_star_unitary_mul_mul (U : Matrix.unitaryGroup (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    ‖(star U : Matrix (Fin n) (Fin n) ℂ) * B * U‖ = ‖B‖ := by
  calc
    _ = ‖(star U : Matrix (Fin n) (Fin n) ℂ) * B‖ :=
      CStarRing.norm_mul_coe_unitary _ U
    _ = ‖B‖ := CStarRing.norm_coe_unitary_mul (star U) B

/-- Conjugation by a unitary preserves the induced `ℓ²` operator norm. -/
theorem l2_opNorm_unitary_mul_mul_star (U : Matrix.unitaryGroup (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    ‖(U : Matrix (Fin n) (Fin n) ℂ) * B * star U‖ = ‖B‖ := by
  calc
    _ = ‖(U : Matrix (Fin n) (Fin n) ℂ) * B‖ :=
      CStarRing.norm_mul_coe_unitary _ (star U)
    _ = ‖B‖ := CStarRing.norm_coe_unitary_mul U B

set_option maxRecDepth 1024 in
/-- The support projection of a positive semidefinite matrix is a contraction
in the induced `ℓ²` operator norm. -/
theorem l2_opNorm_suppProj_le_one {Ω : Matrix (Fin n) (Fin n) ℂ}
    (hΩ : Ω.PosSemidef) : ‖suppProj hΩ‖ ≤ 1 := by
  let U := hΩ.1.eigenvectorUnitary
  let d : Fin n → ℂ := fun i => if hΩ.1.eigenvalues i = 0 then 0 else 1
  change ‖(U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d * star U‖ ≤ 1
  rw [l2_opNorm_unitary_mul_mul_star U (Matrix.diagonal d), Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    by_cases hi : hΩ.1.eigenvalues i = 0 <;> simp [d, hi]

/-- Purely imaginary support powers are contractions in the induced `ℓ²`
operator norm.  They are unitary on the support and zero on the kernel. -/
theorem l2_opNorm_mpow_imag_le_one {Ω : Matrix (Fin n) (Fin n) ℂ}
    (hΩ : Ω.PosSemidef) (t : ℝ) :
    ‖mpow hΩ ((t : ℂ) * Complex.I)‖ ≤ 1 := by
  let A := mpow hΩ ((t : ℂ) * Complex.I)
  have hsq : ‖A‖ * ‖A‖ = ‖suppProj hΩ‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self]
    change ‖star A * A‖ = _
    exact congrArg norm (star_mpow_mul_mpow hΩ t)
  nlinarith [norm_nonneg A, l2_opNorm_suppProj_le_one hΩ]

/-- One imaginary support power followed by one observable. -/
noncomputable def imaginaryFactor {Ω : Matrix (Fin n) (Fin n) ℂ}
    (hΩ : Ω.PosSemidef) (p : ℝ × Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  mpow hΩ ((p.1 : ℂ) * Complex.I) * p.2

/-- Imaginary support powers do not increase the operator norm of the
observable immediately to their right. -/
theorem norm_imaginaryFactor_le {Ω : Matrix (Fin n) (Fin n) ℂ}
    (hΩ : Ω.PosSemidef) (p : ℝ × Matrix (Fin n) (Fin n) ℂ) :
    ‖imaginaryFactor hΩ p‖ ≤ ‖p.2‖ := by
  calc
    ‖imaginaryFactor hΩ p‖ ≤ ‖mpow hΩ ((p.1 : ℂ) * Complex.I)‖ * ‖p.2‖ :=
      norm_mul_le _ _
    _ ≤ 1 * ‖p.2‖ :=
      mul_le_mul_of_nonneg_right (l2_opNorm_mpow_imag_le_one hΩ p.1) (norm_nonneg p.2)
    _ = ‖p.2‖ := one_mul _

/-- Product-form version of `norm_imaginaryFactor_le`. -/
theorem prod_norm_imaginaryFactor_le {Ω : Matrix (Fin n) (Fin n) ℂ}
    (hΩ : Ω.PosSemidef)
    (L : List (ℝ × Matrix (Fin n) (Fin n) ℂ)) :
    (L.map fun p => ‖imaginaryFactor hΩ p‖).prod ≤
      (L.map fun p => ‖p.2‖).prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_le_mul (norm_imaginaryFactor_le hΩ p) ih
        (List.prod_nonneg fun a ha => by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
          exact norm_nonneg (imaginaryFactor hΩ q))
        (norm_nonneg _)

/-- The trace pairing with a positive semidefinite matrix is bounded by its
trace mass times the induced operator norm.  This is the dimension-free
extreme-point estimate for the cyclic-feature interpolation argument. -/
theorem norm_trace_posSemidef_mul_le {Ω : Matrix (Fin n) (Fin n) ℂ}
    (hΩ : Ω.PosSemidef) (B : Matrix (Fin n) (Fin n) ℂ) :
    ‖(Ω * B).trace‖ ≤ (∑ i, hΩ.1.eigenvalues i) * ‖B‖ := by
  let U := hΩ.1.eigenvectorUnitary
  let D : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun i => (hΩ.1.eigenvalues i : ℂ)
  have htrace :
      ((U : Matrix (Fin n) (Fin n) ℂ) * D * star U * B).trace =
        (D * (star U * B * U)).trace := by
    calc
      ((U : Matrix (Fin n) (Fin n) ℂ) * D * star U * B).trace =
          ((U : Matrix (Fin n) (Fin n) ℂ) * (D * star U * B)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((D * star U * B) * U).trace := Matrix.trace_mul_comm _ _
      _ = (D * (star U * B * U)).trace := by simp only [Matrix.mul_assoc]
  have hΩeq := posSemidef_eq_conj_diagonal hΩ
  change Ω = (U : Matrix (Fin n) (Fin n) ℂ) * D * star U at hΩeq
  calc
    ‖(Ω * B).trace‖ =
        ‖((U : Matrix (Fin n) (Fin n) ℂ) * D * star U * B).trace‖ := by rw [hΩeq]
    _ = ‖(D * (star U * B * U)).trace‖ := congrArg norm htrace
    _ ≤ (∑ i, hΩ.1.eigenvalues i) * ‖star U * B * U‖ :=
      norm_trace_diagonal_mul_le hΩ.1.eigenvalues hΩ.eigenvalues_nonneg
        (star (U : Matrix (Fin n) (Fin n) ℂ) * B * U)
    _ = (∑ i, hΩ.1.eigenvalues i) * ‖B‖ := by
      congr 1
      simpa only [Unitary.coe_star] using l2_opNorm_star_unitary_mul_mul U B

/-- A trace-one positive semidefinite matrix defines a norm-one state for the
induced operator norm. -/
theorem norm_trace_density_mul_le {Ω : Matrix (Fin n) (Fin n) ℂ}
    (hΩ : Ω.PosSemidef) (htrace : Ω.trace = 1)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    ‖(Ω * B).trace‖ ≤ ‖B‖ := by
  have hsumC : (∑ i, (hΩ.1.eigenvalues i : ℂ)) = 1 := by
    exact hΩ.1.trace_eq_sum_eigenvalues.symm.trans htrace
  have hsum : (∑ i, hΩ.1.eigenvalues i) = 1 := by
    simpa using congrArg Complex.re hsumC
  calc
    ‖(Ω * B).trace‖ ≤ (∑ i, hΩ.1.eigenvalues i) * ‖B‖ :=
      norm_trace_posSemidef_mul_le hΩ B
    _ = ‖B‖ := by rw [hsum, one_mul]

/-- Extreme-point bound with an arbitrary finite noncommutative product after
the density matrix.  No dimension factor occurs. -/
theorem norm_trace_density_list_prod_le {Ω : Matrix (Fin n) (Fin n) ℂ}
    (hΩ : Ω.PosSemidef) (htrace : Ω.trace = 1)
    (L : List (Matrix (Fin n) (Fin n) ℂ)) (hL : L ≠ []) :
    ‖(Ω * L.prod).trace‖ ≤ (L.map norm).prod := by
  apply (norm_trace_density_mul_le hΩ htrace L.prod).trans
  exact List.norm_prod_le' hL

/-- The boundary estimate when one exponent has real part one and all of its
imaginary part is retained.  This is the one-variable extreme point required
by an iterated three-lines proof. -/
theorem norm_trace_mpow_one_add_imag_mul_le {Ω : Matrix (Fin n) (Fin n) ℂ}
    (hΩ : Ω.PosSemidef) (htrace : Ω.trace = 1) (t : ℝ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    ‖(mpow hΩ (1 + (t : ℂ) * Complex.I) * B).trace‖ ≤ ‖B‖ := by
  calc
    ‖(mpow hΩ (1 + (t : ℂ) * Complex.I) * B).trace‖ =
        ‖(Ω * (mpow hΩ ((t : ℂ) * Complex.I) * B)).trace‖ := by
      rw [← mpow_mul_mpow hΩ 1 ((t : ℂ) * Complex.I), mpow_one, Matrix.mul_assoc]
    _ ≤ ‖mpow hΩ ((t : ℂ) * Complex.I) * B‖ :=
      norm_trace_density_mul_le hΩ htrace _
    _ ≤ ‖mpow hΩ ((t : ℂ) * Complex.I)‖ * ‖B‖ := norm_mul_le _ _
    _ ≤ 1 * ‖B‖ :=
      mul_le_mul_of_nonneg_right (l2_opNorm_mpow_imag_le_one hΩ t) (norm_nonneg B)
    _ = ‖B‖ := one_mul _

/-- Boundary estimate followed by an arbitrary nonempty finite product. -/
theorem norm_trace_mpow_one_add_imag_list_prod_le
    {Ω : Matrix (Fin n) (Fin n) ℂ} (hΩ : Ω.PosSemidef)
    (htrace : Ω.trace = 1) (t : ℝ)
    (L : List (Matrix (Fin n) (Fin n) ℂ)) (hL : L ≠ []) :
    ‖(mpow hΩ (1 + (t : ℂ) * Complex.I) * L.prod).trace‖ ≤
      (L.map norm).prod :=
  (norm_trace_mpow_one_add_imag_mul_le hΩ htrace t L.prod).trans
    (List.norm_prod_le' hL)

/-- Dimension-free cyclic-feature bound at an extreme point of the simplex of
real exponents.  One power has real part one, all remaining powers are purely
imaginary, and the result is exactly the product of the observable operator
norms, with no matrix-dimension factor. -/
theorem cyclic_trace_extreme_point_bound
    {Ω : Matrix (Fin n) (Fin n) ℂ} (hΩ : Ω.PosSemidef)
    (htrace : Ω.trace = 1) (t₀ : ℝ) (O₀ : Matrix (Fin n) (Fin n) ℂ)
    (tail : List (ℝ × Matrix (Fin n) (Fin n) ℂ)) :
    ‖(mpow hΩ (1 + (t₀ : ℂ) * Complex.I) *
        (O₀ :: tail.map (imaginaryFactor hΩ)).prod).trace‖ ≤
      ‖O₀‖ * (tail.map fun p => ‖p.2‖).prod := by
  calc
    _ ≤ ((O₀ :: tail.map (imaginaryFactor hΩ)).map norm).prod :=
      norm_trace_mpow_one_add_imag_list_prod_le hΩ htrace t₀ _
        (List.cons_ne_nil O₀ _)
    _ = ‖O₀‖ * (tail.map fun p => ‖imaginaryFactor hΩ p‖).prod := by
      simp only [List.map_cons, List.prod_cons, List.map_map, Function.comp_def]
    _ ≤ ‖O₀‖ * (tail.map fun p => ‖p.2‖).prod :=
      mul_le_mul_of_nonneg_left (prod_norm_imaginaryFactor_le hΩ tail) (norm_nonneg O₀)

end FRouting
