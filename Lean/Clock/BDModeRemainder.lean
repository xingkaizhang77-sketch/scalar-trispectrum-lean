module
public import PhyslibAlpha.Cosmology.Inflation.Massive.Schlafli.Remainder
public import Clock.BDModeUnique
public import Clock.BDModeArcs
/-! A quantitative remainder in (3.9). Separate the two Euler
frequencies by their logarithmic derivatives. The free equation then
bounds each phase-removed derivative by a constant times x. -/
open Complex Filter Set Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace Clock.BD.Schlafli

def leading (m x : ℝ) :=
  late m*(x:ℂ)^ix m + late (-m)*(x:ℂ)^ix (-m)

/-- Quantitative remainder for the two-frequency expansion. -/
theorem quadratic_error {m : ℝ} (hm : m ≠ 0) :
    (fun x : ℝ => outgoing m x - leading m x) =O[𝓝[>] 0] fun x : ℝ => x^2 := by
  exact Cosmology.Inflation.Massive.Schlafli.quadratic_error hm

end Clock.BD.Schlafli
