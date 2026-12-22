module
public import MWZ.SpectrumShape
public import Mathlib.Order.Filter.Curry
/-! An explicit iterated asymptotic for the integral, with no
interchange of limits. Read the last coordinate first. -/
open Complex Filter Set Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
abbrev pos0 := 𝓝[>] (0:ℝ)
abbrev cuts := ((atBot : Filter ℝ).curry pos0).curry pos0
abbrev path := cuts.curry pos0

lemma cascade {α β : Type} {s : Filter α} {t : Filter β} {f : α × β → ℂ}
    {g : α → ℂ} {c : ℂ} (j : Tendsto g s (𝓝 c))
    (v : ∀ᶠ a in s, Tendsto (fun b => f (a,b)) t (𝓝 (g a))) :
    Tendsto f (s.curry t) (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  rw [eventually_curry_iff]
  filter_upwards [v,Metric.tendsto_nhds.mp j (ε/2) (by positivity)] with a ha ka
  filter_upwards [Metric.tendsto_nhds.mp ha (ε/2) (by positivity)] with b hb
  exact (dist_triangle _ (g a) _).trans_lt (by linarith)

lemma iterated {F : Reg} {z : ℂ} (e : Evaluates F z) :
    Tendsto (fun t : ℝ × ℝ => F t.1 t.2) (pos0.curry pos0) (𝓝 z) := by
  obtain ⟨L,v,u⟩ := e
  exact cascade u (eventually_mem_set.mpr self_mem_nhdsWithin |>.mono v)

lemma swap_bracket {P : (ℝ × ℝ) × ℝ → Prop} :
    (∀ᶠ y in cuts, P y) ↔ ∀ᶠ a in (atBot : Filter ℝ), ∀ᶠ u in pos0.curry pos0, P ((a,u.1),u.2) :=
  Iff.rfl

lemma physical_cuts : ∀ᶠ v in cuts, v.1.1 < 0 ∧ 0<v.1.2 ∧ 0<v.2 := by
  rw [swap_bracket]
  filter_upwards [eventually_lt_atBot (0:ℝ)] with a ha
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin] with e he
  filter_upwards [self_mem_nhdsWithin] with x hx using ⟨ha,he,hx⟩

lemma towards_zero : Tendsto (fun v => v.2) path pos0 :=
  tendsto_snd.mono_left curry_le_prod

variable (p : Model) (K : Mom) (hj : 0<mag (K 1)) (hk : 0<mag (K 2)) (hl : 0<mag (K 3))
  {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

include hk hl in
theorem limit_coeff (hlam : 0<p.l) (eq : mag (K 2) = mag (K 3)) (hz : K 2+K 3=0) (q u : Bool) :
    Tendsto (fun v => coeff p K hj v.1.1 q u v.1.2 v.2) cuts (𝓝 (finalCoeff p K q u)) :=
  cascade (f := fun v : ℝ × ℝ × ℝ => coeff p K hj v.1 q u v.2.1 v.2.2)
    (at_start p K hj q u hlam) (.of_forall fun a => iterated (at_end p K hj hk hl q u a eq hz))

include hk hl in
theorem adjust (hlam : 0<p.l) (eq : mag (K 2) = mag (K 3)) (hz : K 2+K 3=0) :
    Tendsto (fun v => profile p K hj v.1.1.1 v.2 v.1.1.2 v.1.2 - released p K v.2)
      path (𝓝 0) := by
  have v (q u : Bool) : Tendsto (fun t => wave p q u t.2 *
      coeff p K hj t.1.1.1 q u t.1.1.2 t.1.2 - wave p q u t.2 * finalCoeff p K q u)
      path (𝓝 0) := by
    have a : Tendsto (fun t => t.1) path cuts := tendsto_fst.mono_left curry_le_prod
    have j := (((limit_coeff p K hj hk hl hlam eq hz q u).comp a).sub_const (finalCoeff p K q u)).norm
    rw [sub_self,norm_zero] at j
    apply squeeze_zero_norm' _ j
    filter_upwards [towards_zero.eventually self_mem_nhdsWithin] with t ht
    rw [← mul_sub,norm_mul,unit p q u ht,one_mul]
    exact le_rfl
  simpa only [profile,released,← Finset.sum_sub_distrib,Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun q _ => tendsto_finsetSum Finset.univ fun u _ => v q u
end MWZ.Spectrum
