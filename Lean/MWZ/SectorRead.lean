module
public import MWZ.SectorPast
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Take the common past limit in six samples at physical momenta. The local and nonlocal choices are both retained. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Sector
open MWZ.LogPlane MWZ.Window

open MWZ.Probe MWZ.Moving
variable (w : Cutoffs) (p : Model) (k r : ℝ) {s e δ : ℝ}
def triple (e δ θ s : ℝ) :=
  samples p.m s (fun t => sum w θ p (Geometry.quad k r t) t e δ collapsed)
def six (e δ θ s : ℝ) (b : Bool) :=
  (triple w p k r e δ θ s + (if b then -1 else 1) *
      triple w p k r e δ θ (shift p.m s)) / 2

lemma three_samples (hs : 0<s) (he : 0<e) (hd : 0≤δ) :
    ∀ᶠ θ : ℝ in 𝓝 0, Tendsto
      (fun x => Sample.read (clip w x) p e δ (Geometry.quad k r) s) atBot
      (𝓝 (triple w p k r e δ θ s)) := by
  have t {s : ℝ} (h : 0<s) := approach w p h (geometry k r h) he hd
  filter_upwards [t hs,t (Probe.pos p.m hs),t (Probe.pos p.m (Probe.pos p.m hs))] with θ h u v
  exact ((v.1.sub (u.1.const_mul ((gain p.m:ℂ)^2+(gain p.m:ℂ)^4))).add
    (h.1.const_mul ((gain p.m:ℂ)^6))).div_const (den p.m)

lemma six_samples (hs : 0<s) (he : 0<e) (hd : 0≤δ) :
    ∀ᶠ θ : ℝ in 𝓝 0, ∀ b : Bool, Tendsto
      (fun x => Sample.channelPart (clip w x) p e δ (Geometry.quad k r) s b) atBot
      (𝓝 (six w p k r e δ θ s b)) := by
  filter_upwards [three_samples w p k r hs he hd,
    three_samples w p k r (shift_pos p.m hs) he hd] with θ t u
  exact fun b => (t.add (u.const_mul (if b then -1 else 1))).div_const 2

lemma profile (hs : 0<s) (he : 0<e) (hd : 0≤δ) :
    ∀ᶠ θ : ℝ in 𝓝 0, six w p k r e δ θ s = six w p k r e δ 0 s := by
  have t := six_samples w p k r hs he hd
  filter_upwards [t] with θ h
  exact funext fun b => tendsto_nhds_unique (h b) (t.self_of_nhds b)

lemma cauchy {g : ℝ → ℂ}
    (h : ∀ ε : ℝ, 0<ε → ∃ f : ℝ → ℂ, ∃ c : ℂ,
      Tendsto f atBot (𝓝 c) ∧ ∀ x, dist (f x) (g x) < ε) :
    Tendsto g atBot (𝓝 (limUnder atBot g)) := by
  suffices Cauchy (map g atBot) by
    obtain ⟨c,hc⟩ := cauchy_iff_exists_le_nhds.mp this
    have t : Tendsto g atBot (𝓝 c) := hc
    rw [t.limUnder_eq]
    exact t
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
  obtain ⟨f,c,t,hf⟩ := h (ε/4) (by positivity)
  refine ⟨Metric.ball c (ε/2), ?_,fun x hx y hy => ?_⟩
  · rw [mem_map]
    filter_upwards [Metric.tendsto_nhds.mp t (ε/4) (by positivity)] with x hx
    change dist (g x) c < ε/2
    linarith [dist_triangle (g x) (f x) c,dist_comm (g x) (f x),hf x]
  · rw [Metric.mem_ball] at hx hy
    linarith [dist_triangle x c y,dist_comm c y]
end MWZ.Sector
