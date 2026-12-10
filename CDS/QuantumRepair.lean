module

public import Statement

@[expose] public section

/-! The density matrices in the hidden-guess privacy repair. A guess succeeds
with probability (1/N). On that branch we can replace both message states by
positive, trace-one matrices that exactly cancel their previous difference. -/

namespace CDS.Quantum
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open Matrix
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The extra mass in either Jordan part of a difference of two states is
one half of its trace norm. The states need not commute. -/
theorem correction_jordan_traces {A B : Matrix I I ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (htr : A.trace = B.trace) :
    let D := B - A
    (D⁺).trace = ((CFC.abs D).trace.re / 2 : ℝ) ∧
    (D⁻).trace = ((CFC.abs D).trace.re / 2 : ℝ) := by
  let D := B - A
  have hh : IsSelfAdjoint D := hB.isHermitian.sub hA.isHermitian
  have hs := congrArg Matrix.trace (CFC.posPart_add_negPart D hh)
  have hd := congrArg Matrix.trace (CFC.posPart_sub_negPart D hh)
  rw [Matrix.trace_add] at hs
  rw [Matrix.trace_sub, show D.trace = 0 by simp [D, htr]] at hd
  have hp := Complex.nonneg_iff.mp (CFC.posPart_nonneg D).posSemidef.trace_nonneg
  have hn := Complex.nonneg_iff.mp (CFC.negPart_nonneg D).posSemidef.trace_nonneg
  have hsum := congrArg Complex.re hs
  have heq := congrArg Complex.re hd
  simp only [Complex.add_re, Complex.sub_re, Complex.zero_re] at hsum heq
  change (D⁺).trace = _ ∧ (D⁻).trace = _
  constructor <;> apply Complex.ext
  · simp only [Complex.ofReal_re]; linarith
  · simpa only [Complex.ofReal_im] using hp.2.symm
  · simp only [Complex.ofReal_re]; linarith
  · simpa only [Complex.ofReal_im] using hn.2.symm

/-- At miss-to-hit odds (k:1), if the error is at most (1/k) then
two replacement states exactly equalize the unnormalized mixtures. -/
theorem correction_states {A B : Matrix I I ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htrA : A.trace = 1) (htrB : B.trace = 1)
    (k : ℝ) (hk : 0 ≤ k) (hsmall : k * ((CFC.abs (B - A)).trace.re / 2) ≤ 1) :
    ∃ S T : Matrix I I ℂ, S.PosSemidef ∧ T.PosSemidef ∧
      S.trace = 1 ∧ T.trace = 1 ∧ k • A + S = k • B + T := by
  let D := B - A
  let δ := (CFC.abs D).trace.re / 2
  let t := 1 - k * δ
  have ht : 0 ≤ t := sub_nonneg.mpr hsmall
  obtain ⟨hp, hn⟩ := correction_jordan_traces hA hB (htrA.trans htrB.symm)
  change (D⁺).trace = (δ : ℂ) at hp
  change (D⁻).trace = (δ : ℂ) at hn
  refine ⟨k • D⁺ + t • A, k • D⁻ + t • A, ?_, ?_, ?_, ?_, ?_⟩
  · exact (add_nonneg (smul_nonneg hk (CFC.posPart_nonneg D)) (smul_nonneg ht hA.nonneg)).posSemidef
  · exact (add_nonneg (smul_nonneg hk (CFC.negPart_nonneg D)) (smul_nonneg ht hA.nonneg)).posSemidef
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hp, htrA]
    simp [t, Complex.real_smul]
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hn, htrA]
    simp [t, Complex.real_smul]
  · have hh : IsSelfAdjoint D := hB.isHermitian.sub hA.isHermitian
    have hdiff : D⁺ - D⁻ = B - A := CFC.posPart_sub_negPart D hh
    have h := congrArg (fun M : Matrix I I ℂ => k • M) hdiff
    simp only [smul_sub] at h
    have hpos := eq_add_of_sub_eq h
    rw [hpos]
    abel

/-- Two physical correction states for a hidden guess of one of `N` inputs.
Averaging over the guess gives the same state for both secret bits. -/
theorem hidden_guess_states (ρ₀ ρ₁ : Density I) (N : ℕ) (hN : 0 < N)
    (ht : ((N : ℝ) - 1) * (traceNorm (ρ₁.matrix - ρ₀.matrix) / 2) ≤ 1) :
    ∃ σ₀ σ₁ : Density I,
      (1 / (N : ℝ)) • (((N : ℝ) - 1) • ρ₀.matrix + σ₀.matrix) =
      (1 / (N : ℝ)) • (((N : ℝ) - 1) • ρ₁.matrix + σ₁.matrix) := by
  have hk : 0 ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hN)
  obtain ⟨S, T, hS, hT, hs, ht', h⟩ :=
    correction_states ρ₀.positive ρ₁.positive ρ₀.trace_one ρ₁.trace_one _ hk ht
  exact ⟨⟨S, hS, hs⟩, ⟨T, hT, ht'⟩, congrArg (fun M => (1 / (N : ℝ)) • M) h⟩

end
end CDS.Quantum
