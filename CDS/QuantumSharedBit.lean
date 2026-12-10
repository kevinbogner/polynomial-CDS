import CDS.QuantumSharedChoice
import CDS.QuantumLocal
import CDS.QuantumParallel

/-! A uniformly shared classical seed selects a family of simultaneous
local encoders for a classical input bit. The seed can index different
presentations of the four physical registers. -/

namespace CDS.Quantum.SharedChoice

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ} {K : Type} [Fintype K] [DecidableEq K]
variable {A B L R : K → Type}
variable [∀ s, Fintype (L s)] [∀ s, DecidableEq (L s)] [∀ s, Fintype (R s)] [∀ s, DecidableEq (R s)]
variable [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
variable {k a b u v : ℕ} (key : Register k ≃ K)
variable (eL : ∀ s, Register a ≃ L s) (eR : ∀ s, Register b ≃ R s)
variable (eA : ∀ s, Register u ≃ A s) (eB : ∀ s, Register v ≃ B s)
variable (p : ∀ s, Local.Source (Input n × Bit) (Input n) (A s) (B s) (L s) (R s))

/-- The state and both encoders of one branch expressed in the common
physical registers. -/
def registerSource (s : K) :
    Local.Source (Input n × Bit) (Input n) (Register u) (Register v) (Register a) (Register b) where
  shared := Pad.rebaseDensity ((eL s).prodCongr (eR s)) (p s).shared
  alice x := Pad.rebase (eL s) (eA s) ((p s).alice x)
  bob y := Pad.rebase (eR s) (eB s) ((p s).bob y)

omit [Fintype K] [DecidableEq K] in
theorem registerSource_view (s : K) (x y : Input n) (t : Bit) :
    (registerSource eL eR eA eB p s).view (x,t) y =
      ((p s).view (x,t) y).submatrix ((eA s).prodCongr (eB s)) ((eA s).prodCongr (eB s)) :=
  Pad.rebase_both (eL s) (eR s) (eA s) (eB s) ((p s).alice (x,t)) ((p s).bob y) (p s).shared.matrix

variable (D : Input n → Input n → Channel (Register u × Register v) Qubit)

/-- Each sender uses its own classical input and its copy of the seed.
Only Alice's classical input includes the secret bit. -/
def bitProtocol : Parallel.BitProtocol n :=
  let Z := fun j : Register k => registerSource eL eR eA eB p (key j)
  { aliceShare := k+a
    bobShare := k+b
    aliceMessage := u
    bobMessage := v
    shared := Pad.rebaseDensity ((shareCast k a).prodCongr (shareCast k b))
      (state (fun j => (Z j).shared))
    alice x t := Pad.rebase (shareCast k a) (Equiv.refl _) (controlled (fun j => (Z j).alice (x,t)))
    bob y := Pad.rebase (shareCast k b) (Equiv.refl _) (controlled (fun j => (Z j).bob y))
    recover := D }

omit [Fintype K] [DecidableEq K] in
theorem bitProtocol_cost :
    (bitProtocol key eL eR eA eB p D).cost = u+v+a+b+2*k := by
  change u+v+(k+a)+(k+b) = _
  omega

omit [DecidableEq K] in
theorem bitProtocol_message (x y : Input n) (t : Bit) :
    (bitProtocol key eL eR eA eB p D).message x y t =
    ((Fintype.card K : ℝ)⁻¹) • ∑ s : K, ((p s).view (x,t) y).submatrix
      ((eA s).prodCongr (eB s)) ((eA s).prodCongr (eB s)) := by
  let Z := fun j : Register k => registerSource eL eR eA eB p (key j)
  let C := fun j => (Z j).alice (x,t)
  let G := fun j => (Z j).bob y
  let T := state (fun j => (Z j).shared)
  let H := fun s : K => ((p s).view (x,t) y).submatrix
      ((eA s).prodCongr (eB s)) ((eA s).prodCongr (eB s))
  calc
    _ = (controlled C).both (controlled G) T.matrix :=
      Pad.rebase_both (shareCast k a) (shareCast k b) (Equiv.refl _) (Equiv.refl _) _ _ _
    _ = ((Fintype.card (Register k) : ℝ)⁻¹) • ∑ j : Register k, (Z j).view (x,t) y :=
      joint_average C G (fun j => (Z j).shared.matrix)
    _ = ((Fintype.card (Register k) : ℝ)⁻¹) • ∑ j : Register k, H (key j) := by
      congr 1
      exact Finset.sum_congr rfl fun j _ => registerSource_view eL eR eA eB p (key j) x y t
    _ = _ := by rw [Fintype.card_congr key, key.sum_comp H]

end
end CDS.Quantum.SharedChoice
