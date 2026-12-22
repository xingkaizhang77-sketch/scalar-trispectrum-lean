module
public import MWZ.BDHalves
/-! Pass the exact Fubini decomposition through the actual common
time cutoff estimate. No limit of a separately divergent term is used. -/
open Filter Clock Clock.Bulk Clock.Bulk.SK MWZ.Window
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Link
open MWZ.Window.Late
variable (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    {s d D : ℝ} (hd : 0 < d) (hD : 0 < D)

def decomposed (X : MWZ.Late.Legs) (s : ℝ) (w : Cutoffs) :=
  let k := mom X.p X.q X.r X.s
  pureDyson w p p.BG k + (Split.halves w p s k + Split.timeOrder w p k +
    orders otherCollapsed w p p.BG k)

def defect (X : MWZ.Late.Legs) (s : ℝ) :=
  observation (fun w => dyson4 w p p.BG X - decomposed p X s w)

include hd in
theorem defect_eq {X : MWZ.Late.Legs} (hs : 0 < s)
    (b : HardBand d D (mom X.p X.q X.r X.s)) (m : mag (X.p+X.q) = s) :
    defect p X s = treeError p X s := by
  have j : X.p+X.q+(X.r+X.s) = 0 := by rw [← add_assoc]; exact X.conservation
  simp only [treeError,defect,decomposed,replaced,Split.ninety_eight _ p hs hd b j m]

include pot hg hd hD
theorem bound_halves {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ X : MWZ.Late.Legs,
      HardBand d D (mom X.p X.q X.r X.s) → mag (X.p+X.q) = s →
      ∃ z, Tendsto (defect p X s e) (𝓝[>] (0:ℝ)) (𝓝 z) ∧ ‖z‖ ≤ C*s^2 := by
  obtain ⟨C,c,h⟩ := averaged_replacement p g pot hg hd hD he
  refine ⟨C,c,fun s hs X b m => ?_⟩
  rw [defect_eq p hd hs b m]
  exact h s hs X b m

variable (X : ℝ → MWZ.Late.Legs)
    (band : ∀ᶠ s in 𝓝[>] (0:ℝ), HardBand d D (mom (X s).p (X s).q (X s).r (X s).s) ∧
      mag ((X s).p + (X s).q) = s)
include band

theorem soft_halves {e : ℝ} (he : 0 < e) :
    Tendsto (fun s => limUnder (𝓝[>] (0:ℝ)) (defect p (X s) s e)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply (soft_error p g pot hg hd hD X band he).congr'
  filter_upwards [band,self_mem_nhdsWithin] with s u hs
  rw [defect_eq p hd hs u.1 u.2]

theorem remove_past :
    Tendsto (fun e => limUnder (𝓝[>] (0:ℝ)) (fun s =>
      limUnder (𝓝[>] (0:ℝ)) (defect p (X s) s e))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (soft_halves p g pot hg hd hD X band he).limUnder_eq.symm
end MWZ.Link
