module
public import MWZ.TiltTags
/-! All 98 ordered terms of the specified routing. At fixed e the
two complex clocks here still involve actual regulated moments. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Tilt
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Probe
variable (p : Model) (K : Mom) (hj : 0<mag (K 1)) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom}
  {a d D : ℝ} (H : Family Y X a d D) (w : Cutoffs) {h e : ℝ}

def integralSum (e h : ℝ) :=
  ∑ q : Bool, ∑ z : Tag, arm w p q (K 0) (K 1) e (K 2) (K 3) z h
def leading (e : ℝ) :=
  ∑ q : Bool, ∑ z : Tag, plain w p q (mag (K 1)) e (K 2) (K 3) z
def strength (q u : Bool) (e : ℝ) :=
  left p hj q w.a u * ∑ z : Tag, osc w p q e (K 2) (K 3) u z
def profile (e h : ℝ) :=
  ∑ q : Bool, ∑ u : Bool, wave p q u h * strength p K hj w q u e

theorem off_sum (hh : 0<h) :
    integralSum p K w 0 h = Spectrum.integralSum p K w 0 h := by
  simp only [integralSum,Spectrum.integralSum,off_arm w p _ hh]

include H in
theorem remove (hh : 0<h) :
    let K := sortedMom (X 0)
    Tendsto (fun e => integralSum p K w e h) pos0 (𝓝 (orderedRest (phys w hh) p (change K h))) := by
  intro K
  rw [← Spectrum.original p K w hh,← off_sum p K w hh]
  exact tendsto_finsetSum Finset.univ (fun q _ => tendsto_finsetSum Finset.univ
    (fun z _ => fixed_arm w p (Trace.pos H 0) (Trace.pos H 1) q (Trace.pos H 2)
      (Trace.pos H 3) hh (Trace.aligned H).1.1 z))

include H in
theorem expansion (he : 0<e) :
    let K := sortedMom (X 0)
    Tendsto (fun h => (integralSum p K w e h - (h:ℂ)^3 * leading p K w e) /
      (h:ℂ)^(9/2:ℂ) + profile p K (Trace.pos H 1) w e h) pos0 (𝓝 0) := by
  intro K
  have v := tendsto_finsetSum Finset.univ (fun q _ => tendsto_finsetSum Finset.univ
    (fun z _ => each w p (Trace.pos H 0) (Trace.pos H 1) q (Trace.pos H 2)
      (Trace.pos H 3) he (Trace.aligned H).1.1 z))
  simp only [Finset.sum_const_zero,Finset.sum_add_distrib,← Finset.sum_div,
    Finset.sum_sub_distrib,← Finset.mul_sum] at v
  apply v.congr'
  apply Eventually.of_forall
  intro h
  apply congrArg₂ (· + ·) rfl
  unfold profile strength
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,K]

include H in
theorem raw (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (hh : 0<h) (m : sortedMom (X 0) = change K h) :
    let r := phys w hh
    Tendsto (fun s => Link.dyson4 r p p.BG (Y s) - Local.four p s (X 0) r r)
      pos0 (𝓝 (integralSum p K w 0 h + Link.complementary r p (X 0))) := by
  rw [off_sum p K w hh]
  exact raw_limit p H g pot hg w K hh m
end MWZ.Tilt
