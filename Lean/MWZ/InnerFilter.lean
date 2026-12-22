module
public import MWZ.InnerTotal
/-! Eliminate both analytic coefficients by dilations of the samples alone and take the future limit first. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Inner
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded

open MWZ.Join MWZ.Spectrum MWZ.Wedge
variable (p : Model) (r : ℝ) {a e : ℝ} {F : ℝ × ℝ → ℂ}
lemma finishes.dilate (f : finishes F) {v : ℝ} (hv : 0<v) :
    finishes (fun x => F (v*x.1,x.2)) := (Spectrum.shrink hv).eventually f

lemma finishes.divide (f : finishes F) (c : ℝ → ℂ) :
    finishes (fun x => F x / c x.1) := by
  unfold finishes at *
  filter_upwards [f] with h d using d.divide (c h)

lemma combination (f : finishes F) (L : List Labels) :
    finishes (fun x => comb p r (fun h => F (h,x.2)) L x.1) := by
  induction L with
  | nil => exact f
  | cons i L ih =>
    by_cases u : r = freqAt p i
    · simp only [comb,ite_eq_left u]; exact ih
    let s := freqAt p i
    let t := stretch r s
    simp only [comb,ite_eq_right u]
    exact ((ih.dilate (Join.positive r s)).sub (ih.scale (fun _ => tone s t))).divide
      (fun _ => tone r t - tone s t)
lemma measurement (f : finishes F) :
    finishes (fun x => Join.measured p r (fun h => F (h,x.2)) x.1) := by
  have d := ((f.dilate (by norm_num : (0:ℝ)<4)).sub
    (f.scale (fun _ => (4:ℂ)^3))).divide (fun h => (↑(4*h:ℝ):ℂ)^(9/2:ℂ))
  exact ((combination p r d Finset.univ.toList).divide (tone r)).divide (fun _ => modulated r)

lemma finishes.adjust (f : finishes F) : finishes (Strip.adjust r F) :=
  (((f.dilate (by norm_num : (0:ℝ)<4)).scale (fun _ => tone r 4)).sub
    (f.scale (fun _ => 8))).divide (fun _ => tone r 4-8)


variable {K : Mom} (h0 : 0<mag (K 0)) (h1 : 0<mag (K 1))
    (h2 : 0<mag (K 2)) (h3 : 0<mag (K 3)) (al : mag (K 0)=mag (K 1))
variable (hz : K 0+K 1=0) (hp : 0<p.l) (ha : a<0) (he : 0<e) (he' : e≤1)
  (F : Cutoffs → ℝ → ℂ) (hf : ∀ᶠ h in pos0, ∀ w, F w h = Join.integral w p K e h)

lemma exact_read (h b : ℝ) :
    Join.measured p r (fun t => subtracted p K a e F (t,b)) h =
      readAt p a r F (h,b) - Join.measured p r (Strip.moment (Strip.allSigns p K e b)) h := by
  simp only [subtracted,Wedge.linear p r (fun t => F (W a b) t -
    (t:ℂ)^3 * Tilt.leading p K (W a b) e) (Strip.moment (Strip.allSigns p K e b)),
    Even.remove_cubic,readAt]
include h0 h1 h2 h3 al hz hp ha he he' hf
theorem endpoint : finishes (Strip.adjust r (readAt p a r F)) := by
  have m := measurement p r (fixed p h0 h1 h2 h3 al hz hp ha he he' F hf)
  apply (m.adjust r).congr
  filter_upwards [start] with x hx
  simp only [Strip.adjust,exact_read,mul_sub,Strip.scale_moment p r _ hx.1]
  ring

theorem successive :
    Tendsto (fun h => limUnder future (fun b => Strip.adjust r (readAt p a r F) (h,b))) pos0
      (𝓝 (Wedge.group p (Wedge.coeff p K e (frozen p K a)) r)) := by
  apply Strip.nested p r h0 h1 h2 h3 al hz hp ha he he' F hf
  filter_upwards [endpoint p r h0 h1 h2 h3 al hz hp ha he he' F hf] with h d using d.out
end MWZ.Inner
