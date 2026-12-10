module

public import CDS.QuantumPadDiamond
public import CDS.QuantumPadRegister
public import CDS.QuantumBasis

@[expose] public section

namespace CDS.Quantum.Pad

open Matrix
open scoped BigOperators ComplexOrder Kronecker

noncomputable section

/-- Two independent binary decoding outcomes supply the putative Pauli key. -/
def keyProb (P : Bool → Bool → ℝ) (e : Key × Key) : ℝ :=
  (4 : ℝ)⁻¹ * P e.1.1 e.2.1 * P e.1.2 e.2.2

theorem keyProb_pos {P : Bool → Bool → ℝ} (pos : ∀ b j, 0 ≤ P b j) (i : Key × Key) :
    0 ≤ keyProb P i := by
  unfold keyProb
  exact mul_nonneg (mul_nonneg (by norm_num) (pos _ _)) (pos _ _)

theorem keyProb_total {P : Bool → Bool → ℝ} (total : ∀ b, ∑ j, P b j = 1) :
    ∑ i, keyProb P i = 1 := by
  rw [Fintype.sum_prod_type]
  have h (k : Key) : ∑ j : Key, keyProb P (k,j) = (4:ℝ)⁻¹ := by
    rw [Fintype.sum_prod_type]
    simp only [keyProb, ← Finset.mul_sum, total, mul_one]
  simp [h, Key, Fintype.card_prod]

theorem keyProb_bad {P : Bool → Bool → ℝ} (pos : ∀ b j, 0 ≤ P b j)
    (total : ∀ b, ∑ j, P b j = 1) (ε : ℝ) (wrong : ∀ b j, j ≠ b → P b j ≤ ε) :
    (∑ i : Key × Key, if i.1 = i.2 then 0 else keyProb P i) ≤ 2*ε := by
  have wrongSum (b : Bool) : (∑ j, if b = j then 0 else P b j) ≤ ε := by
    cases b <;> simpa [Fintype.sum_bool] using wrong _ _ (by decide)
  have he (k : Key) : (∑ j : Key, if k = j then 0 else keyProb P (k,j)) ≤ ε / 2 := by
    let u j := if k.1 = j then 0 else P k.1 j
    let v j := if k.2 = j then 0 else P k.2 j
    have hu : ∑ j, u j ≤ ε := wrongSum k.1
    have hv : ∑ j, v j ≤ ε := wrongSum k.2
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ a, ∑ b, (4:ℝ)⁻¹ * (u a * P k.2 b + P k.1 a * v b) := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        rcases k with ⟨x,y⟩
        dsimp [u,v,keyProb]
        by_cases hx : x=a <;> by_cases hy : y=b <;> simp [hx,hy,mul_add] <;>
          nlinarith [mul_nonneg (pos x a) (pos y b)]
      _ = (4:ℝ)⁻¹ * ((∑ a, u a) + ∑ b, v b) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, total, mul_one]
        rw [← Finset.sum_mul, total, one_mul]
      _ ≤ _ := by linarith
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : Key, ε / 2 := Finset.sum_le_sum fun k _ => he k
    _ = _ := by simp [Key, Fintype.card_prod]; ring

theorem keyRecovery_bound {P : Bool → Bool → ℝ} (pos : ∀ b j, 0 ≤ P b j)
    (total : ∀ b, ∑ j, P b j = 1) (ε : ℝ) (wrong : ∀ b j, j ≠ b → P b j ≤ ε) :
    DiamondBound (keyRecovery (keyProb P)) id (4*ε) := by
  intro r ρ
  have h := keyRecovery_diamond _ (keyProb_pos pos) (keyProb_total total) r ρ
  linarith [keyProb_bad pos total ε wrong]

/-- Joint message on an encrypted qubit and two fresh quantum disclosure states. -/
def quantumCipher {I : Type} (ρ : Bool → Operator I) (M : Operator Qubit) :
    Operator (Qubit × (I × I)) :=
  ∑ k : Key, (4 : ℂ)⁻¹ • (cipher k M ⊗ₖ (ρ k.1 ⊗ₖ ρ k.2))

theorem quantumCipher_private {I : Type} [Fintype I] [DecidableEq I] (ρ : Bool → Density I)
    (equal : (ρ true).matrix = (ρ false).matrix) :
    ∃ σ : Density (Qubit × (I × I)), quantumCipher (fun b => (ρ b).matrix) = replace σ := by
  let d : Density Qubit := ⟨(2 : ℂ)⁻¹ • 1, by
    have h : (0 : ℂ) ≤ (2 : ℂ)⁻¹ := by
      simpa only [Complex.ofReal_inv, Complex.ofReal_ofNat] using
        (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹))
    exact Matrix.PosSemidef.one.smul h, by norm_num [Matrix.trace_smul, Qubit]⟩
  let s := ρ false
  let aux := s.matrix ⊗ₖ s.matrix
  have p := d.positive.kronecker (s.positive.kronecker s.positive)
  have t : (d.matrix ⊗ₖ aux).trace = 1 := by simp [aux, Matrix.trace_kronecker, d.trace_one, s.trace_one]
  refine ⟨⟨d.matrix ⊗ₖ aux, p,t⟩, ?_⟩
  have hs (b : Bool) : (ρ b).matrix = s.matrix := by cases b <;> simp [s,equal]
  funext M
  ext ⟨i,u⟩ ⟨j,v⟩
  have ht := congrFun (congrFun (twirl M) i) j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at ht
  simp only [quantumCipher, hs, replace, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kronecker_apply]
  change ∑ k : Key, 4⁻¹ * (cipher k M i j * aux u v) =
    M.trace * (d.matrix i j * aux u v)
  simp_rw [← mul_assoc, ← Finset.sum_mul, ht]
  rfl

end
end CDS.Quantum.Pad
