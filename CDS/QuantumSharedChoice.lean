module

public import CDS.QuantumPadRegister

@[expose] public section

/-! A uniformly random branch shared by both senders. They store a copy of
the branch label on each side, together with the branch's shared mixed
state, and independently control their channels on their own copy. -/

namespace CDS.Quantum.SharedChoice

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

noncomputable section

variable {K I J O P : Type} [Fintype K] [DecidableEq K] [Nonempty K]
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Fintype O] [Fintype P]

/-- Retain the block labeled `k` in a copied classical register. -/
def project (I : Type) [DecidableEq I] (k : K) : Matrix I (K × I) ℂ :=
  fun i z => if z.1 = k then (1 : Operator I) i z.2 else 0

omit [Nonempty K] in
theorem project_pair (s t : K) :
    project I s * (project I t)ᴴ = if s = t then 1 else 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, project]
  by_cases h : s = t
  · subst t
    simp [apply_ite, Matrix.one_apply]
  · simp [apply_ite, ite_mul, h, Ne.symm h]

omit [Nonempty K] in
theorem project_complete :
    ∑ k : K, (project I k)ᴴ * project I k = 1 := by
  ext ⟨s,i⟩ ⟨t,j⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, project]
  by_cases h : s = t
  · subst t
    by_cases hij : i = j <;> simp [apply_ite, Matrix.one_apply, hij, Ne.symm, Prod.ext_iff]
  · simp [apply_ite, h, Matrix.one_apply, Prod.ext_iff]

def branchKraus (C : K → Channel I O) (u : Σ k, Fin (C k).krausCount) : Matrix O (K × I) ℂ :=
  (C u.1).kraus u.2 * project I u.1

omit [Nonempty K] in
theorem branch_complete (C : K → Channel I O) :
    ∑ u, (branchKraus C u)ᴴ * branchKraus C u = 1 := by
  calc
    _ = ∑ k : K, (project I k)ᴴ * (∑ l, ((C k).kraus l)ᴴ * (C k).kraus l) * project I k := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      simp_rw [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      simp only [branchKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by simp only [Channel.complete, Matrix.mul_one, project_complete]

def controlled (C : K → Channel I O) : Channel (K × I) O :=
  Pad.ofKraus (branchKraus C) (branch_complete C)

def injection (I J : Type) [DecidableEq I] [DecidableEq J] (k : K) :
    Matrix ((K × I) × (K × J)) (I × J) ℂ := (project I k)ᴴ ⊗ₖ (project J k)ᴴ

def flag (k : K) (M : Operator (I × J)) : Operator ((K × I) × (K × J)) :=
  injection I J k * M * (injection I J k)ᴴ

omit [Nonempty K] in
theorem injection_complete (k : K) : (injection I J k)ᴴ * injection I J k = 1 := by
  rw [injection, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, project_pair, project_pair]
  simp

/-- The state with one classical copy of the label in each local share. -/
def state (σ : K → Density (I × J)) : Density ((K × I) × (K × J)) where
  matrix := ((Fintype.card K : ℝ)⁻¹) • ∑ k, flag k (σ k).matrix
  positive := by
    apply Matrix.PosSemidef.smul
    · exact Matrix.posSemidef_sum _ fun k _ => (σ k).positive.mul_mul_conjTranspose_same _
    · positivity
  trace_one := by
    simp only [Matrix.trace_smul, Matrix.trace_sum, flag, Matrix.trace_mul_cycle (injection I J _),
      injection_complete, Matrix.one_mul, Density.trace_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card K : ℂ) ≠ 0)

omit [Nonempty K] in
private theorem component (C : K → Channel I O) (s k : K) (l : Fin (C s).krausCount) :
    branchKraus C ⟨s,l⟩ * (project I k)ᴴ = if s = k then (C s).kraus l else 0 := by
  rw [branchKraus, Matrix.mul_assoc, project_pair]
  by_cases h : s = k <;> simp [h]

omit [Nonempty K] in
theorem controlled_flag (C : K → Channel I O) (D : K → Channel J P) (k : K)
    (M : Operator (I × J)) :
    (controlled C).both (controlled D) (flag k M) = (C k).both (D k) M := by
  let UA := Σ j, Fin (C j).krausCount
  let UB := Σ j, Fin (D j).krausCount
  let term (u : UA) (v : UB) := (branchKraus C u ⊗ₖ branchKraus D v) *
    flag k M * (branchKraus C u ⊗ₖ branchKraus D v)ᴴ
  have H (u : UA) : ∑ v : Fin (Fintype.card UB), term u ((Fintype.equivFin UB).symm v) =
      ∑ v, term u v := (Fintype.equivFin UB).symm.sum_comp (term u)
  change (∑ u : Fin (Fintype.card UA), ∑ v : Fin (Fintype.card UB),
    term ((Fintype.equivFin UA).symm u) ((Fintype.equivFin UB).symm v)) = _
  simp_rw [H]
  rw [(Fintype.equivFin UA).symm.sum_comp (fun u => ∑ v, term u v)]
  have split (s t : K) (a : Fin (C s).krausCount) (b : Fin (D t).krausCount) :
      term ⟨s,a⟩ ⟨t,b⟩ =
      if s = k ∧ t = k then ((C s).kraus a ⊗ₖ (D t).kraus b) * M *
        ((C s).kraus a ⊗ₖ (D t).kraus b)ᴴ else 0 := by
    let B := branchKraus C ⟨s,a⟩ ⊗ₖ branchKraus D ⟨t,b⟩
    have e : term ⟨s,a⟩ ⟨t,b⟩ = (B * injection I J k) * M * (B * injection I J k)ᴴ := by
      simp only [term, B, flag, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [e]
    have hb : B * injection I J k = (if s = k then (C s).kraus a else 0) ⊗ₖ
      (if t = k then (D t).kraus b else 0) := by
      unfold B injection
      rw [← Matrix.mul_kronecker_mul, component, component]
    rw [hb]
    by_cases h : s = k <;> by_cases h' : t = k <;> simp [h,h']
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_sigma, Finset.sum_eq_single k]
    · simp [split]
    · intro t _ ht
      simp [split, ht]
    · simp
  · intro s _ hs
    apply Finset.sum_eq_zero
    intro a _
    rw [Fintype.sum_sigma]
    simp [split, hs]
  · simp

omit [Fintype K] [Nonempty K] [Fintype I] [Fintype J] in
private theorem inj_entry (k : K) (z : (K × I) × (K × J)) (v : I × J) :
    injection I J k z v =
      if z.1.1 = k ∧ z.2.1 = k then (1 : Operator (I × J)) (z.1.2,z.2.2) v else 0 := by
  rcases z with ⟨⟨s,a⟩,⟨t,b⟩⟩
  rcases v with ⟨i,j⟩
  change star (if s = k then (1 : Operator I) i a else 0) *
    star (if t = k then (1 : Operator J) j b else 0) = _
  by_cases hs : s = k <;> by_cases ht : t = k <;> by_cases ha : a = i <;> by_cases hb : b = j <;>
    simp_all [Matrix.one_apply, Prod.ext_iff, eq_comm]

omit [Fintype K] [Nonempty K] in
theorem flag_apply (k : K) (M : Operator (I × J)) (a b : (K × I) × (K × J)) :
    flag k M a b =
    if a.1.1 = k ∧ a.2.1 = k ∧ b.1.1 = k ∧ b.2.1 = k then
      M (a.1.2,a.2.2) (b.1.2,b.2.2) else 0 := by
  simp only [flag, Matrix.mul_apply, Matrix.conjTranspose_apply, inj_entry]
  by_cases ha : a.1.1 = k ∧ a.2.1 = k <;> by_cases hb : b.1.1 = k ∧ b.2.1 = k
  · simp [ha.1,ha.2,hb.1,hb.2, Matrix.one_apply, ite_mul, apply_ite]
  · simp [ha.1,ha.2,hb]
  · simp [ha,hb.1,hb.2]
  · simp [ha,hb]

omit [Nonempty K] in
theorem joint_average (C : K → Channel I O) (D : K → Channel J P) (M : K → Operator (I × J)) :
    (controlled C).both (controlled D) (((Fintype.card K : ℝ)⁻¹) • ∑ k, flag k (M k)) =
    ((Fintype.card K : ℝ)⁻¹) • ∑ k, (C k).both (D k) (M k) := by
  let A := controlled C
  let B := controlled D
  let branch (a : Fin A.krausCount) (b : Fin B.krausCount) (k : K) :=
    let V := A.kraus a ⊗ₖ B.kraus b
    V * flag k (M k) * Vᴴ
  have he (k : K) : ∑ a, ∑ b, branch a b k = (C k).both (D k) (M k) :=
    controlled_flag C D k (M k)
  simp_rw [← he]
  change (∑ a, ∑ b, (A.kraus a ⊗ₖ B.kraus b) * _ * (A.kraus a ⊗ₖ B.kraus b)ᴴ) = _
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, ← Finset.smul_sum]
  congr 1
  change (∑ a, ∑ b, ∑ k, branch a b k) = _
  calc
    _ = ∑ a, ∑ k, ∑ b, branch a b k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

section Protocol

variable (k a b u v : ℕ)

def shareCast (k a : ℕ) : Register (k+a) ≃ Register k × Register a :=
  Fintype.equivOfCardEq (by simp [Register, pow_add])

def attachKey {I J : Type} : I × (K × J) ≃ K × (I × J) where
  toFun t := (t.2.1,(t.1,t.2.2))
  invFun t := (t.2.1,(t.1,t.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

variable {n : ℕ}
variable (σ : Register k → Density (Register a × Register b))
variable (AC : Register k → Input n → Channel (Qubit × Register a) (Register u))
variable (BC : Register k → Input n → Channel (Register b) (Register v))

/-- The selected branch costs `k` additional qubits on each side for its
copied `k`-bit classical label. Message registers keep their original sizes. -/
def protocol (D : Input n → Input n → Channel (Register u × Register v) Qubit) : Protocol n where
  aliceShare := k+a
  bobShare := k+b
  aliceMessage := u
  bobMessage := v
  shared := Pad.rebaseDensity ((shareCast k a).prodCongr (shareCast k b)) (state σ)
  alice x := Pad.rebase (((Equiv.refl Qubit).prodCongr (shareCast k a)).trans attachKey) (Equiv.refl _)
    (controlled (fun s => AC s x))
  bob y := Pad.rebase (shareCast k b) (Equiv.refl _) (controlled (fun s => BC s y))
  recover := D

theorem cost (D : Input n → Input n → Channel (Register u × Register v) Qubit) :
    (protocol k a b u v σ AC BC D).cost = u + v + a + b + 2*k := by
  change u + v + (k+a) + (k+b) = _
  omega

private theorem scalar_guard (h : Prop) [Decidable h] (z c w : ℂ) :
    z * (c * (if h then w else 0)) = c * (if h then z*w else 0) := by
  by_cases hh : h
  · simpa [hh] using mul_left_comm z c w
  · simp [hh]

theorem message_eq_average (D : Input n → Input n → Channel (Register u × Register v) Qubit)
    (x y : Input n) (X : Operator Qubit) :
    (protocol k a b u v σ AC BC D).message x y X =
      ((Fintype.card (Register k) : ℝ)⁻¹) • ∑ s : Register k,
        (AC s x).both (BC s y)
          (fun i j => X i.1.1 j.1.1 * (σ s).matrix (i.1.2,i.2) (j.1.2,j.2)) := by
  let ei := ((Equiv.refl Qubit).prodCongr (shareCast k a)).trans attachKey
  let ej := shareCast k b
  let C := fun s => AC s x
  let B := fun s => BC s y
  let M : Register k → Operator ((Qubit × Register a) × Register b) := fun s i j =>
    X i.1.1 j.1.1 * (σ s).matrix (i.1.2,i.2) (j.1.2,j.2)
  let Z := ((Fintype.card (Register k) : ℝ)⁻¹) • ∑ s, flag s (M s)
  have matrix_input (i j : (Qubit × Register (k+a)) × Register (k+b)) :
      X i.1.1 j.1.1 * (protocol k a b u v σ AC BC D).shared.matrix (i.1.2,i.2) (j.1.2,j.2) =
      Z ((ei.prodCongr ej) i) ((ei.prodCongr ej) j) := by
    change X i.1.1 j.1.1 * (((Fintype.card (Register k) : ℝ)⁻¹) • ∑ s, flag s (σ s).matrix)
      ((shareCast k a i.1.2),(shareCast k b i.2)) ((shareCast k a j.1.2),(shareCast k b j.2)) = _
    dsimp only [Z]
    simp only [Matrix.smul_apply, Matrix.sum_apply, flag_apply, Complex.real_smul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    exact scalar_guard _ _ _ _
  have hi : (fun i j : (Qubit × Register (k+a)) × Register (k+b) =>
      X i.1.1 j.1.1 * (protocol k a b u v σ AC BC D).shared.matrix (i.1.2,i.2) (j.1.2,j.2)) =
      Z.submatrix (ei.prodCongr ej) (ei.prodCongr ej) :=
    funext fun i => funext (matrix_input i)
  apply Eq.trans (congrArg (((protocol k a b u v σ AC BC D).alice x).both
    ((protocol k a b u v σ AC BC D).bob y)) hi)
  exact (Pad.rebase_both ei ej (Equiv.refl _) (Equiv.refl _) (controlled C) (controlled B) Z).trans
    (joint_average C B M)

end Protocol
end
end CDS.Quantum.SharedChoice
