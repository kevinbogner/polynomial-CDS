import FRouting.InnerProductSign
import FRouting.FiniteDiamondCorrectness
import FRouting.FiniteKrausConstant
import FRouting.FiniteKrausPartialTrace
import FRouting.FiniteKrausReindex

/-!
# Published external hypotheses

This is the only module in which results cited from outside the paper are
represented as hypotheses.  They are definitions of propositions passed to
downstream theorems, not Lean axioms.

The Liu comparison, the Forster Walsh specialization, and the qubit
specialization of the published Schrodinger-picture KSW
information-disturbance theorem are stated below.  The KSW statement uses
the paper's full, unhalved diamond-error convention.  Its bipartite output is
ordered with Bob's factor first and Alice's factor second.
-/

namespace FRouting

open Matrix

universe uA uB uK

/-- The qubit specialization of the published Schrodinger-picture KSW
information-disturbance theorem used by the paper.

For an isometry from the input qubit to `B x A`, Alice's channel discards the
first factor and is reindexed along `eA`; Bob's complementary channel discards
the second factor and is reindexed along `eB`.  If a recovery from Alice's
reindexed output reconstructs the input within full, unhalved diamond error
`epsilon`, then Bob's complementary channel is within
`2 * sqrt epsilon` of a constant channel. -/
def KswSchrodingerDiamondHypothesis : Prop :=
  ∀ {A : Type uA} {B : Type uB}
      [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      {a b : ℕ} (eA : A ≃ Fin a) (eB : B ≃ Fin b)
      (V : Matrix (B × A) (Fin 2) ℂ) (hV : Vᴴ * V = 1)
      {K : Type uK} [Fintype K]
      (D : FiniteKrausChannel K (Fin a) (Fin 2))
      (epsilon : ℝ),
    0 ≤ epsilon →
      FiniteKrausChannel.FullDiamondErrorAtMost
        (D.comp
          ((FiniteKrausChannel.reindex eA).comp
            ((FiniteKrausChannel.discardFirst B A).comp
              (FiniteKrausChannel.ofIsometry V hV))))
        (FiniteKrausChannel.identity :
          FiniteKrausChannel (Fin 1) (Fin 2) (Fin 2))
        epsilon →
      ∃ zeta : DensityMatrix b,
        FiniteKrausChannel.FullDiamondErrorAtMost
          ((FiniteKrausChannel.reindex eB).comp
            ((FiniteKrausChannel.discardSecond B A).comp
              (FiniteKrausChannel.ofIsometry V hV)))
          (FiniteKrausChannel.constant (n := 2) zeta)
          (2 * Real.sqrt epsilon)

/-- Liu's SLD comparison in the paper's unhalved trace-distance
normalization. -/
def LiuSldComparisonHypothesis : Prop :=
  ∀ {n : ℕ} (ρ σ : DensityMatrix n),
    densityTraceDistance ρ σ ^ 2 / 2 ≤ densitySldStatistic ρ σ ∧
      densitySldStatistic ρ σ ≤ densityTraceDistance ρ σ

theorem liu_sld_lower (hLiu : LiuSldComparisonHypothesis)
    {n : ℕ} (ρ σ : DensityMatrix n) :
    densityTraceDistance ρ σ ^ 2 / 2 ≤ densitySldStatistic ρ σ :=
  (hLiu ρ σ).1

theorem liu_sld_upper (hLiu : LiuSldComparisonHypothesis)
    {n : ℕ} (ρ σ : DensityMatrix n) :
    densitySldStatistic ρ σ ≤ densityTraceDistance ρ σ :=
  (hLiu ρ σ).2

/-- The Walsh specialization of Forster's sign-rank lower bound used by the
paper. -/
def ForsterWalshHypothesis : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (signRank (walsh n) : ℝ)

/-- The external Walsh bound transferred to the paper's Boolean sign
convention. -/
theorem signRank_innerProduct_lower
    (hForster : ForsterWalshHypothesis) (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) / 2) ≤
      (signRank (booleanSignMatrix (innerProductBool n)) : ℝ) := by
  rw [signRank_innerProduct_eq_signRank_walsh]
  exact hForster n hn

end FRouting
