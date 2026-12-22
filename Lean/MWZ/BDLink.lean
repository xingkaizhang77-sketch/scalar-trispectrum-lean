module
public import MWZ.BDAbel
public import MWZ.BridgeSum
/-! Actual residual on the common SK contour. Take the soft limit
inside the positive damping prescription, then send the damping to zero. -/
open Filter Clock Clock.Bulk Clock.Bulk.SK MWZ.Window
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Link
open MWZ.Window.Late

def treeError (p : Model) (X : MWZ.Late.Legs) (s : ℝ) :=
  observation (fun w => dyson4 w p p.BG X - replaced p X s w)

theorem averaged_replacement (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    {d D e : ℝ} (hd : 0 < d) (hD : 0 < D) (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ X : MWZ.Late.Legs,
      HardBand d D (mom X.p X.q X.r X.s) → mag (X.p + X.q) = s →
      ∃ z, Tendsto (treeError p X s e) (𝓝[>] (0:ℝ)) (𝓝 z) ∧ ‖z‖ ≤ C*s^2 := by
  obtain ⟨_,f,v,h,_,_,_⟩ := certificate p g pot hg
  obtain ⟨R⟩ := available p
  refine ⟨|R.fee d D e|,abs_nonneg _,?_⟩
  intro s hs X band norm
  have cons : X.p+X.q+(X.r+X.s) = 0 := by rw [← add_assoc]; exact X.conservation
  have a := ends R g pot hg hd hD hs band cons norm
  obtain ⟨z,t,j⟩ := R.averaged he a (d := d) (D := D)
    (fun _ l => R.bound g pot hg l hd hD hs band cons norm)
  refine ⟨z,?_,j.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))⟩
  simp only [treeError,difference_full h]
  exact t

variable (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    {d D : ℝ} (hd : 0 < d) (hD : 0 < D) (X : ℝ → MWZ.Late.Legs)
    (band : ∀ᶠ s in 𝓝[>] (0:ℝ), HardBand d D (mom (X s).p (X s).q (X s).r (X s).s) ∧
      mag ((X s).p + (X s).q) = s)
include pot hg hd hD band

theorem soft_error {e : ℝ} (he : 0 < e) :
    Tendsto (fun s => limUnder (𝓝[>] (0:ℝ)) (treeError p (X s) s e))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,_,h⟩ := averaged_replacement p g pot hg hd hD he
  have v : Tendsto (fun s : ℝ => C*s^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))).pow 2).const_mul C
  apply squeeze_zero_norm' _ v
  filter_upwards [band,self_mem_nhdsWithin] with s u hs
  obtain ⟨z,t,j⟩ := h s hs (X s) u.1 u.2
  rw [t.limUnder_eq]
  exact j

theorem iterated_error :
    Tendsto (fun e => limUnder (𝓝[>] (0:ℝ)) (fun s =>
      limUnder (𝓝[>] (0:ℝ)) (treeError p (X s) s e))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (soft_error p g pot hg hd hD X band he).limUnder_eq.symm
end MWZ.Link
