import Mathlib
import FRouting.VariationalInverse

/-!
# Hilbert-Schmidt space of Hermitian matrices and the Lyapunov superoperator

Formalizes the real inner product space of Hermitian complex matrices with the
Hilbert-Schmidt inner product `⟨A, B⟩_HS = re (Tr (A B))`, the trace pairing
in the paper's SLD formula `eq:chi-sld` and moments `eq:moment-def`,
together with the Lyapunov superoperator `L_Σ(X) = (Σ X + X Σ) / 2`.

Main declarations, on the carrier `selfAdjoint (Matrix (Fin n) (Fin n) ℂ)`:

* `FRouting.innerHermitianHS` (T1): the real inner product
  `⟪x, y⟫ = ((x * y).trace).re`, upgraded to `NormedAddCommGroup` and
  `InnerProductSpace ℝ` instances via `InnerProductSpace.Core`
  (no such instance pre-exists in Mathlib).
* `FRouting.trace_mul_hermitian_star_eq` (T1a): `Tr (A B)` is real for
  Hermitian `A`, `B`.
* `FRouting.lyapMap` (T2): the Lyapunov map as a bundled `ℝ`-linear
  endomorphism of the Hermitian matrices.
* `FRouting.lyapMap_symm` (T3): symmetry of `lyapMap` for the
  Hilbert-Schmidt inner product.
* `FRouting.inner_lyapMap_self_nonneg` (T4): positivity of the quadratic form
  of `lyapMap` when `Σ` is positive semidefinite.
* `FRouting.lyap_trial_le_quadratic` (T5): the instantiation of
  `FRouting.trial_le_quadratic` at `lyapMap`, the form consumed by the
  smoothing lemma.
-/

namespace FRouting

open Matrix
open scoped ComplexOrder RealInnerProductSpace

variable {n : ℕ}

/-- The coercion of a self-adjoint element of the matrix star ring is a
Hermitian matrix. -/
theorem coe_isHermitian (x : selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) :
    ((x : Matrix (Fin n) (Fin n) ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
  exact selfAdjoint.mem_iff.mp x.prop

/-- T1a: for Hermitian `A` and `B` the trace of `A * B` is fixed by complex
conjugation, hence real. -/
theorem trace_mul_hermitian_star_eq {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    star ((A * B).trace) = (A * B).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
    Matrix.trace_mul_comm]

/-- T1a, imaginary-part form: for Hermitian `A` and `B` the trace of `A * B`
has vanishing imaginary part. -/
theorem trace_mul_hermitian_im {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace).im = 0 :=
  Complex.conj_eq_iff_im.mp (trace_mul_hermitian_star_eq hA hB)

/-- T1: the Hilbert-Schmidt inner product `⟨A, B⟩ = re (Tr (A B))` on
Hermitian matrices. -/
instance innerHermitianHS : Inner ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) :=
  ⟨fun x y =>
    (((x : Matrix (Fin n) (Fin n) ℂ) * (y : Matrix (Fin n) (Fin n) ℂ)).trace).re⟩

theorem inner_def (x y : selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) :
    ⟪x, y⟫ =
      (((x : Matrix (Fin n) (Fin n) ℂ) * (y : Matrix (Fin n) (Fin n) ℂ)).trace).re :=
  rfl

/-- T1: the norm induced by the Hilbert-Schmidt inner product. -/
noncomputable instance : NormedAddCommGroup (selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ
    (selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) _ _ _
    { toInner := inferInstance
      conj_inner_symm := fun x y => by
        simp only [starRingEnd_apply, star_trivial]
        exact congrArg Complex.re
          (Matrix.trace_mul_comm (y : Matrix (Fin n) (Fin n) ℂ) (x : Matrix (Fin n) (Fin n) ℂ))
      re_inner_nonneg := fun x => by
        have h := (Matrix.posSemidef_conjTranspose_mul_self
          (x : Matrix (Fin n) (Fin n) ℂ)).trace_nonneg
        rw [(coe_isHermitian x).eq] at h
        have h2 := (Complex.le_def.mp h).1
        rw [Complex.zero_re] at h2
        exact h2
      add_left := fun x y z => by
        show (((x : Matrix (Fin n) (Fin n) ℂ) + (y : Matrix (Fin n) (Fin n) ℂ))
              * (z : Matrix (Fin n) (Fin n) ℂ)).trace.re
            = ((x : Matrix (Fin n) (Fin n) ℂ) * (z : Matrix (Fin n) (Fin n) ℂ)).trace.re
              + ((y : Matrix (Fin n) (Fin n) ℂ) * (z : Matrix (Fin n) (Fin n) ℂ)).trace.re
        rw [add_mul, Matrix.trace_add, Complex.add_re]
      smul_left := fun x y r => by
        simp only [starRingEnd_apply, star_trivial]
        show ((r • (x : Matrix (Fin n) (Fin n) ℂ)) * (y : Matrix (Fin n) (Fin n) ℂ)).trace.re
            = r * ((x : Matrix (Fin n) (Fin n) ℂ) * (y : Matrix (Fin n) (Fin n) ℂ)).trace.re
        rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
      definite := fun x hx => by
        have hpsd := Matrix.posSemidef_conjTranspose_mul_self
          (x : Matrix (Fin n) (Fin n) ℂ)
        have h0 : (((x : Matrix (Fin n) (Fin n) ℂ))ᴴ
            * (x : Matrix (Fin n) (Fin n) ℂ)).trace = 0 := by
          have h1 := hpsd.trace_nonneg
          apply Complex.ext
          · rw [Complex.zero_re, (coe_isHermitian x).eq]
            exact hx
          · exact ((Complex.le_def.mp h1).2).symm
        exact Subtype.ext (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0) }

/-- T1: the Hilbert-Schmidt real inner product space structure on Hermitian
matrices. -/
noncomputable instance : InnerProductSpace ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) :=
  InnerProductSpace.ofCore _

/-- T2: the Lyapunov superoperator `L_A(X) = (A X + X A) / 2` of the paper,
as a bundled `ℝ`-linear endomorphism of the Hermitian matrices. -/
noncomputable def lyapMap (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    selfAdjoint (Matrix (Fin n) (Fin n) ℂ) →ₗ[ℝ]
      selfAdjoint (Matrix (Fin n) (Fin n) ℂ) where
  toFun X :=
    ⟨(1 / 2 : ℝ) • (A * (X : Matrix (Fin n) (Fin n) ℂ)
        + (X : Matrix (Fin n) (Fin n) ℂ) * A), by
      have hX : star (X : Matrix (Fin n) (Fin n) ℂ) = X :=
        selfAdjoint.mem_iff.mp X.prop
      rw [selfAdjoint.mem_iff, star_smul, star_trivial, star_add, star_mul, star_mul,
        hA.star_eq, hX,
        add_comm ((X : Matrix (Fin n) (Fin n) ℂ) * A)
          (A * (X : Matrix (Fin n) (Fin n) ℂ))]⟩
  map_add' X Y := by
    apply Subtype.ext
    show (1 / 2 : ℝ) • (A * ((X : Matrix (Fin n) (Fin n) ℂ) + (Y : Matrix (Fin n) (Fin n) ℂ))
          + ((X : Matrix (Fin n) (Fin n) ℂ) + (Y : Matrix (Fin n) (Fin n) ℂ)) * A)
        = (1 / 2 : ℝ) • (A * (X : Matrix (Fin n) (Fin n) ℂ)
            + (X : Matrix (Fin n) (Fin n) ℂ) * A)
          + (1 / 2 : ℝ) • (A * (Y : Matrix (Fin n) (Fin n) ℂ)
              + (Y : Matrix (Fin n) (Fin n) ℂ) * A)
    rw [mul_add, add_mul]
    module
  map_smul' r X := by
    apply Subtype.ext
    show (1 / 2 : ℝ) • (A * (r • (X : Matrix (Fin n) (Fin n) ℂ))
          + (r • (X : Matrix (Fin n) (Fin n) ℂ)) * A)
        = r • ((1 / 2 : ℝ) • (A * (X : Matrix (Fin n) (Fin n) ℂ)
            + (X : Matrix (Fin n) (Fin n) ℂ) * A))
    rw [Matrix.mul_smul, Matrix.smul_mul]
    module

@[simp] theorem coe_lyapMap_apply (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (X : selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) :
    ((lyapMap A hA X : selfAdjoint (Matrix (Fin n) (Fin n) ℂ))
        : Matrix (Fin n) (Fin n) ℂ)
      = (1 / 2 : ℝ) • (A * (X : Matrix (Fin n) (Fin n) ℂ)
          + (X : Matrix (Fin n) (Fin n) ℂ) * A) :=
  rfl

/-- T3: the Lyapunov map is symmetric for the Hilbert-Schmidt inner product. -/
theorem lyapMap_symm (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (X Y : selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) :
    ⟪lyapMap A hA X, Y⟫ = ⟪X, lyapMap A hA Y⟫ := by
  rw [inner_def, inner_def, coe_lyapMap_apply, coe_lyapMap_apply]
  refine congrArg Complex.re ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add,
    ← mul_assoc ((X : Matrix (Fin n) (Fin n) ℂ)) A ((Y : Matrix (Fin n) (Fin n) ℂ)),
    ← mul_assoc ((X : Matrix (Fin n) (Fin n) ℂ)) ((Y : Matrix (Fin n) (Fin n) ℂ)) A]
  have key : (A * (X : Matrix (Fin n) (Fin n) ℂ) * (Y : Matrix (Fin n) (Fin n) ℂ)).trace
      = ((X : Matrix (Fin n) (Fin n) ℂ) * (Y : Matrix (Fin n) (Fin n) ℂ) * A).trace := by
    rw [mul_assoc, Matrix.trace_mul_comm]
  rw [key,
    add_comm (((X : Matrix (Fin n) (Fin n) ℂ) * (Y : Matrix (Fin n) (Fin n) ℂ) * A).trace)
      (((X : Matrix (Fin n) (Fin n) ℂ) * A * (Y : Matrix (Fin n) (Fin n) ℂ)).trace)]

/-- The quadratic form of the Lyapunov map is the real part of `Tr (X A X)`. -/
theorem inner_lyapMap_self (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (X : selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) :
    ⟪X, lyapMap A hA X⟫
      = (((X : Matrix (Fin n) (Fin n) ℂ) * A * (X : Matrix (Fin n) (Fin n) ℂ)).trace).re := by
  rw [inner_def, coe_lyapMap_apply]
  have h : ((X : Matrix (Fin n) (Fin n) ℂ)
        * ((1 / 2 : ℝ) • (A * (X : Matrix (Fin n) (Fin n) ℂ)
            + (X : Matrix (Fin n) (Fin n) ℂ) * A))).trace
      = (1 / 2 : ℝ) •
          ((((X : Matrix (Fin n) (Fin n) ℂ) * A * (X : Matrix (Fin n) (Fin n) ℂ)).trace)
            + (((X : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ) * A).trace)) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, mul_add, Matrix.trace_add,
      ← mul_assoc ((X : Matrix (Fin n) (Fin n) ℂ)) A ((X : Matrix (Fin n) (Fin n) ℂ)),
      ← mul_assoc ((X : Matrix (Fin n) (Fin n) ℂ)) ((X : Matrix (Fin n) (Fin n) ℂ)) A]
  have key : ((X : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ) * A).trace
      = ((X : Matrix (Fin n) (Fin n) ℂ) * A * (X : Matrix (Fin n) (Fin n) ℂ)).trace := by
    rw [Matrix.trace_mul_comm,
      ← mul_assoc A ((X : Matrix (Fin n) (Fin n) ℂ)) ((X : Matrix (Fin n) (Fin n) ℂ)),
      Matrix.trace_mul_comm (A * (X : Matrix (Fin n) (Fin n) ℂ)) ((X : Matrix (Fin n) (Fin n) ℂ)),
      ← mul_assoc ((X : Matrix (Fin n) (Fin n) ℂ)) A ((X : Matrix (Fin n) (Fin n) ℂ))]
  rw [h, key, ← two_smul ℝ
      ((((X : Matrix (Fin n) (Fin n) ℂ) * A * (X : Matrix (Fin n) (Fin n) ℂ)).trace)),
    smul_smul]
  norm_num

/-- T4: for positive semidefinite `A` the quadratic form of the Lyapunov map
is nonnegative. -/
theorem inner_lyapMap_self_nonneg (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hpsd : A.PosSemidef) (X : selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) :
    0 ≤ ⟪X, lyapMap A hA X⟫ := by
  rw [inner_lyapMap_self]
  have h1 : (((X : Matrix (Fin n) (Fin n) ℂ))ᴴ * A
      * (X : Matrix (Fin n) (Fin n) ℂ)).PosSemidef :=
    hpsd.conjTranspose_mul_mul_same (X : Matrix (Fin n) (Fin n) ℂ)
  rw [(coe_isHermitian X).eq] at h1
  have h2 := (Complex.le_def.mp h1.trace_nonneg).1
  rwa [Complex.zero_re] at h2

/-- T5: the variational trial-value bound (display eq:variational-inverse of
an earlier version of the manuscript) instantiated at the Lyapunov map. This
is the form consumed by the smoothing lemma. -/
theorem lyap_trial_le_quadratic (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hpsd : A.PosSemidef) (u X : selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) :
    2 * ⟪lyapMap A hA u, X⟫ - ⟪X, lyapMap A hA X⟫ ≤ ⟪u, lyapMap A hA u⟫ :=
  trial_le_quadratic (lyapMap A hA) (lyapMap_symm A hA)
    (fun Y => inner_lyapMap_self_nonneg A hA hpsd Y) u X

end FRouting
