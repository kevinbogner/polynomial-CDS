module

public import CDS.Code

@[expose] public section

namespace CDS.GoodCode

noncomputable section

variable {l k : ℕ} (c : GoodCode l k)

/-- Choose a nearest codeword in either coset. Its first coordinate names the secret bit. -/
def nearest (v : Fin l → Bit) : Bit × (Fin k → Bit) :=
  Classical.choose (Finite.exists_min (fun z : Bit × (Fin k → Bit) => hammingDist v (c.enc z.1 z.2)))

theorem nearest_wrong (v : Fin l → Bit) (s : Bit) (u : Fin k → Bit)
    (h : (c.nearest v).1 ≠ s) : l ≤ 20 * hammingDist v (c.enc s u) := by
  let z := c.nearest v
  have hmin : hammingDist v (c.enc z.1 z.2) ≤ hammingDist v (c.enc s u) :=
    Classical.choose_spec (Finite.exists_min (fun w : Bit × (Fin k → Bit) =>
      hammingDist v (c.enc w.1 w.2))) (s,u)
  have hsep : l ≤ 10 * hammingDist (c.enc z.1 z.2) (c.enc s u) := by
    have hne : z.1 ≠ s := h
    rcases bit_cases z.1 with h0 | h1 <;> rcases bit_cases s with rfl | rfl <;>
      simp_all only [ne_eq, zero_ne_one, one_ne_zero]
    · exact c.far _ _
    · rw [hammingDist_comm]; exact c.far _ _
  have tri := hammingDist_triangle (c.enc z.1 z.2) v (c.enc s u)
  rw [hammingDist_comm (c.enc z.1 z.2) v] at tri
  omega

end
end CDS.GoodCode
