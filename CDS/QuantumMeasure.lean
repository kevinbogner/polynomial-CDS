import CDS.QuantumRouting

/-! Perfect simultaneous measurement using independent routers for a predicate
and its complement. Alice encodes the input in four qubits. The two parties
recover one routed qubit each and measure the parity of their two local qubits.
Pulling the joint measurement effect back through the encoder checks the law
for every input operator. -/

namespace CDS.Quantum.Measure

open Matrix MeasureCircuit

noncomputable section

/-- The four-qubit encoding preserves the norm of every input state. -/
theorem encoder_gram : encoderᵀ * encoder = 1 := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
/-- Both parities coincide and their common value has the prescribed basis effect.
All entries in this four-qubit identity are rational. -/
theorem parity_pullback : ∀ (h : Bool) (s t : Qubit),
    encoderᵀ * jointEffect h s t * encoder = if s = t then basisEffect h s else 0 := by
  decide +kernel

private theorem cast_transpose {I J : Type} (V : Matrix I J ℚ) :
    (V.map (Rat.castHom ℂ))ᴴ = Vᵀ.map (Rat.castHom ℂ) := by
  ext i j
  exact star_ratCast _

theorem encoder_isometry :
    (encoder.map (Rat.castHom ℂ))ᴴ * (encoder.map (Rat.castHom ℂ)) = 1 := by
  rw [cast_transpose, ← Matrix.map_mul, encoder_gram]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem complex_pullback (h : Bool) (s t : Qubit) :
    (encoder.map (Rat.castHom ℂ))ᴴ * ((jointEffect h s t).map (Rat.castHom ℂ)) *
        (encoder.map (Rat.castHom ℂ)) =
      if s = t then (basisEffect h s).map (Rat.castHom ℂ) else 0 := by
  rw [cast_transpose, ← Matrix.map_mul, ← Matrix.map_mul, parity_pullback]
  split
  · rfl
  · exact Matrix.map_zero _ (map_zero _)

theorem born (h : Bool) (s t : Qubit) (M : Operator Qubit) :
    let V := encoder.map (Rat.castHom ℂ)
    ((V * M * Vᴴ) * ((jointEffect h s t).map (Rat.castHom ℂ))).trace =
      if s = t then (M * (basisEffect h s).map (Rat.castHom ℂ)).trace else 0 := by
  let V := encoder.map (Rat.castHom ℂ)
  let E := (jointEffect h s t).map (Rat.castHom ℂ)
  change (V * M * Vᴴ * E).trace = _
  calc
    (V * M * Vᴴ * E).trace = (V * (M * Vᴴ * E)).trace := by simp only [Matrix.mul_assoc]
    _ = (M * Vᴴ * E * V).trace := Matrix.trace_mul_comm _ _
    _ = (M * (Vᴴ * E * V)).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [show Vᴴ * E * V = _ from complex_pullback h s t]
      split <;> simp

theorem route_identity (X : Operator MeasureWires) : route id id X = X := rfl

/-- Run both routers in parallel, send D, and read the two local parities. -/
theorem of_routers {n : ℕ} (p q : RoutingProtocol n) {f : Input n → Input n → Bool}
    (hp : p.Perfect f) (hq : q.Perfect (fun x y => !(f x y))) :
    (MeasureProtocol.mk p q).Perfect f := by
  intro x y s t M
  have hg : (if f x y then q.aliceOutput x y else q.bobOutput x y) = id := by
    cases h : f x y <;> simpa [h] using hq x y
  change (route (if f x y then p.bobOutput x y else p.aliceOutput x y)
    (if f x y then q.aliceOutput x y else q.bobOutput x y) _ * _).trace = _
  rw [hp x y, hg, route_identity]
  exact born _ _ _ _

theorem polynomial : PolynomialRouting → PolynomialMeasure := by
  rintro ⟨C,h⟩
  refine ⟨C+C+1, ?_⟩
  intro n hn f
  obtain ⟨p,hp,hpc⟩ := h n hn f
  obtain ⟨q,hq,hqc⟩ := h n hn (fun x y => !(f x y))
  refine ⟨⟨p,q⟩, of_routers p q hp hq, ?_⟩
  change p.cost + q.cost + 1 ≤ _
  calc
    p.cost + q.cost + 1 ≤ C*n^24 + C*n^24 + n^24 :=
      Nat.add_le_add (Nat.add_le_add hpc hqc) (Nat.one_le_pow _ _ hn)
    _ = _ := by ring

end
end CDS.Quantum.Measure
