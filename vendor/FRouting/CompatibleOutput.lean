import FRouting.WhitenedCompatibility

/-!
# Compatible output from Schmidt-coordinate channel data

This file formalizes the algebraic content of the paper's compatible-output
formula.  A shared pure state is supplied through its Schmidt weights, while
the two local maps are supplied by their values on matrix units.  The common
column-side family lets the average and half-difference retain the same
`d^2` product index.  No positivity or trace-preservation premise is needed
for this finite expansion identity.
-/

namespace FRouting

open scoped BigOperators Kronecker

universe uX uY uI uJ

variable {X : Type uX} {Y : Type uY}
variable {I : Type uI} {J : Type uJ}
variable [Fintype I] [Fintype J]

/-- Coefficient of the `(r,s)` Schmidt matrix-unit term. -/
noncomputable def schmidtCoefficient {d : ℕ} (lam : Fin d → ℝ)
    (p : SchmidtPair d) : ℂ :=
  (Real.sqrt (lam p.1) * Real.sqrt (lam p.2) : ℝ)

/-- Row-side factor for one fixed computational-basis qubit input. -/
noncomputable def schmidtOutputLeft {d : ℕ} (lam : Fin d → ℝ)
    (E : Bool → X → Fin d → Fin d → Matrix I I ℂ)
    (q : Bool) (x : X) (p : SchmidtPair d) : Matrix I I ℂ :=
  schmidtCoefficient lam p • E q x p.1 p.2

/-- Bob-side output obtained by applying the two local maps termwise to the
Schmidt expansion of the shared pure state. -/
noncomputable def schmidtCompatibleOutput {d : ℕ} (lam : Fin d → ℝ)
    (E : Bool → X → Fin d → Fin d → Matrix I I ℂ)
    (F : Y → Fin d → Fin d → Matrix J J ℂ)
    (q : Bool) (x : X) (y : Y) : Matrix (I × J) (I × J) ℂ :=
  ∑ p : SchmidtPair d,
    schmidtOutputLeft lam E q x p ⊗ₖ F y p.1 p.2

/-- The compatible-product expansion of a fixed-input output is obtained
directly from the Schmidt-pair sum. -/
noncomputable def schmidtCompatibleOutputExpansion {d : ℕ} (lam : Fin d → ℝ)
    (E : Bool → X → Fin d → Fin d → Matrix I I ℂ)
    (F : Y → Fin d → Fin d → Matrix J J ℂ) (q : Bool) :
    CompatibleProductExpansion (SchmidtPair d)
      (schmidtCompatibleOutput lam E F q) where
  left x p := schmidtOutputLeft lam E q x p
  right p y := F y p.1 p.2
  eq_sum _x _y := rfl

/-- Row factor for the average of the two computational-basis outputs. -/
noncomputable def schmidtAverageLeft {d : ℕ} (lam : Fin d → ℝ)
    (E : Bool → X → Fin d → Fin d → Matrix I I ℂ)
    (x : X) (p : SchmidtPair d) : Matrix I I ℂ :=
  (2 : ℂ)⁻¹ •
    (schmidtOutputLeft lam E false x p + schmidtOutputLeft lam E true x p)

/-- Row factor for the half-difference of the two computational-basis
outputs. -/
noncomputable def schmidtDifferenceLeft {d : ℕ} (lam : Fin d → ℝ)
    (E : Bool → X → Fin d → Fin d → Matrix I I ℂ)
    (x : X) (p : SchmidtPair d) : Matrix I I ℂ :=
  (2 : ℂ)⁻¹ •
    (schmidtOutputLeft lam E false x p - schmidtOutputLeft lam E true x p)

/-- Compatible Schmidt-pair expansion of the output average. -/
noncomputable def schmidtCompatibleAverage {d : ℕ} (lam : Fin d → ℝ)
    (E : Bool → X → Fin d → Fin d → Matrix I I ℂ)
    (F : Y → Fin d → Fin d → Matrix J J ℂ)
    (x : X) (y : Y) : Matrix (I × J) (I × J) ℂ :=
  ∑ p : SchmidtPair d,
    schmidtAverageLeft lam E x p ⊗ₖ F y p.1 p.2

/-- Compatible Schmidt-pair expansion of the output half-difference. -/
noncomputable def schmidtCompatibleDifference {d : ℕ} (lam : Fin d → ℝ)
    (E : Bool → X → Fin d → Fin d → Matrix I I ℂ)
    (F : Y → Fin d → Fin d → Matrix J J ℂ)
    (x : X) (y : Y) : Matrix (I × J) (I × J) ℂ :=
  ∑ p : SchmidtPair d,
    schmidtDifferenceLeft lam E x p ⊗ₖ F y p.1 p.2

omit [Fintype I] [Fintype J] in
/-- The termwise average agrees with the matrix average of the two output
states. -/
theorem schmidtCompatibleAverage_eq {d : ℕ} (lam : Fin d → ℝ)
    (E : Bool → X → Fin d → Fin d → Matrix I I ℂ)
    (F : Y → Fin d → Fin d → Matrix J J ℂ) (x : X) (y : Y) :
    schmidtCompatibleAverage lam E F x y =
      (2 : ℂ)⁻¹ •
        (schmidtCompatibleOutput lam E F false x y +
          schmidtCompatibleOutput lam E F true x y) := by
  unfold schmidtCompatibleAverage schmidtCompatibleOutput schmidtAverageLeft
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _hp
  rw [Matrix.smul_kronecker, Matrix.add_kronecker]

omit [Fintype I] [Fintype J] in
/-- The termwise half-difference agrees with the matrix half-difference of
the two output states. -/
theorem schmidtCompatibleDifference_eq {d : ℕ} (lam : Fin d → ℝ)
    (E : Bool → X → Fin d → Fin d → Matrix I I ℂ)
    (F : Y → Fin d → Fin d → Matrix J J ℂ) (x : X) (y : Y) :
    schmidtCompatibleDifference lam E F x y =
      (2 : ℂ)⁻¹ •
        (schmidtCompatibleOutput lam E F false x y -
          schmidtCompatibleOutput lam E F true x y) := by
  unfold schmidtCompatibleDifference schmidtCompatibleOutput schmidtDifferenceLeft
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _hp
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.smul_apply, Matrix.kronecker_apply, Matrix.sub_apply]
  ring

/-- The average has compatible product length exactly indexed by the `d^2`
Schmidt pairs. -/
noncomputable def schmidtCompatibleAverageExpansion {d : ℕ} (lam : Fin d → ℝ)
    (E : Bool → X → Fin d → Fin d → Matrix I I ℂ)
    (F : Y → Fin d → Fin d → Matrix J J ℂ) :
    CompatibleProductExpansion (SchmidtPair d)
      (schmidtCompatibleAverage lam E F) where
  left := schmidtAverageLeft lam E
  right p y := F y p.1 p.2
  eq_sum _x _y := rfl

/-- The half-difference has compatible product length exactly indexed by the
same `d^2` Schmidt pairs. -/
noncomputable def schmidtCompatibleDifferenceExpansion {d : ℕ}
    (lam : Fin d → ℝ)
    (E : Bool → X → Fin d → Fin d → Matrix I I ℂ)
    (F : Y → Fin d → Fin d → Matrix J J ℂ) :
    CompatibleProductExpansion (SchmidtPair d)
      (schmidtCompatibleDifference lam E F) where
  left := schmidtDifferenceLeft lam E
  right p y := F y p.1 p.2
  eq_sum _x _y := rfl

/-- Scaling a compatible family is absorbed into its row factors and does
not change the product index. -/
noncomputable def CompatibleProductExpansion.smul
    {K : Type*} [Fintype K]
    {O : X → Y → Matrix (I × J) (I × J) ℂ}
    (e : CompatibleProductExpansion K O) (c : ℂ) :
    CompatibleProductExpansion K (fun x y ↦ c • O x y) where
  left x k := c • e.left x k
  right := e.right
  eq_sum x y := by
    rw [e.eq_sum x y, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _hk
    rw [Matrix.smul_kronecker]

omit [Fintype I] [Fintype J] in
/-- After smoothing scales the average and half-difference by `1-s`, both
families still have exactly the common `d^2` compatible index. -/
theorem smoothed_schmidt_compatible {d : ℕ} (lam : Fin d → ℝ)
    (E : Bool → X → Fin d → Fin d → Matrix I I ℂ)
    (F : Y → Fin d → Fin d → Matrix J J ℂ) (s : ℝ) :
    (∃ _ : CompatibleProductExpansion (SchmidtPair d)
        (fun x y ↦ (1 - (s : ℂ)) • schmidtCompatibleDifference lam E F x y),
      Fintype.card (SchmidtPair d) = d ^ 2) ∧
    (∃ _ : CompatibleProductExpansion (SchmidtPair d)
        (fun x y ↦ (1 - (s : ℂ)) • schmidtCompatibleAverage lam E F x y),
      Fintype.card (SchmidtPair d) = d ^ 2) := by
  exact ⟨⟨(schmidtCompatibleDifferenceExpansion lam E F).smul (1 - s),
      card_schmidtPair d⟩,
    ⟨(schmidtCompatibleAverageExpansion lam E F).smul (1 - s),
      card_schmidtPair d⟩⟩

/-- Direct composition of the Schmidt output formula with product whitening.
The preconditioned difference has `d^2` terms; subtracting the product
reference term from the preconditioned average gives `d^2+1` terms. -/
theorem whitened_schmidt_compatibility {d : ℕ} (lam : Fin d → ℝ)
    (E : Bool → X → Fin d → Fin d → Matrix I I ℂ)
    (F : Y → Fin d → Fin d → Matrix J J ℂ) (s : ℝ)
    (WX : X → Matrix I I ℂ) (WY : Y → Matrix J J ℂ)
    (PX : X → Matrix I I ℂ) (PY : Y → Matrix J J ℂ) :
    (∃ _ : CompatibleProductExpansion (SchmidtPair d)
        (productWhitening WX WY
          (fun x y ↦ (1 - (s : ℂ)) •
            schmidtCompatibleDifference lam E F x y)),
      Fintype.card (SchmidtPair d) = d ^ 2) ∧
    (∃ _ : CompatibleProductExpansion (Option (SchmidtPair d))
        (fun x y ↦
          productWhitening WX WY
              (fun x y ↦ (1 - (s : ℂ)) •
                schmidtCompatibleAverage lam E F x y) x y -
            PX x ⊗ₖ PY y),
      Fintype.card (Option (SchmidtPair d)) = d ^ 2 + 1) := by
  exact whitened_compatibility d WX WY
    (fun x y ↦ (1 - (s : ℂ)) • schmidtCompatibleDifference lam E F x y)
    (fun x y ↦ (1 - (s : ℂ)) • schmidtCompatibleAverage lam E F x y)
    PX PY (schmidtCompatibleDifferenceExpansion lam E F |>.smul (1 - s))
    (schmidtCompatibleAverageExpansion lam E F |>.smul (1 - s))

end FRouting
