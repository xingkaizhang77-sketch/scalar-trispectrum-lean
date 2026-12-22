module
public import MWZ.ExchangeGradientPair

/-! The physical reading of the two charged derivative terms. At
nonzero q the full two-branch Wick integral is convergent at late time.
We take its Abel boundary value at that q before projecting either tone. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeGradient
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.ExchangeAbel MWZ.ExchangeLate MWZ.ExchangeSqueezed

def partialT (p : Model) (B : ℂ) (i j s : ℝ → Vec) (q e : ℝ) (w : ℝ × ℝ) :=
  ∫ t in w.1..w.2, original p B i j s false q e t + original p B i j s true q e t

def released (p : Model) (B : ℂ) (i j s : ℝ → Vec) (q e : ℝ) :=
  limUnder Tilt.ends (partialT p B i j s q e)

def rest (p : Model) (P : Bool → Wave) (i j : ℝ → Vec) (q e : ℝ) :=
  eval (moving p false i j q e) (contract p P false q) +
  eval (moving p true i j q e) (contract p P true q)

def Ordered (p : Model) (B : ℂ) (i j s : ℝ → Vec) (R v : ℝ) : Prop :=
  (∀ᶠ q in pos0, ∀ e : ℝ, 0<e →
    Tendsto (partialT p B i j s q e) Tilt.ends (𝓝 (released p B i j s q e))) ∧
  Terminal (released p B i j s) v (result p R v) ∧
  SK.Reads (fun w => ∫ x in w.a..w.b, density p R v x) (result p R v)

variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave}
  {i j s : ℝ → Vec} {R v : ℝ} (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0)
  (pr : Prepared p P) (hR : 0<R) (c : Moving R i j s) (hv : v^2=p.m^2)
include h hp ha hR c hv

lemma resolve_time (g : ∀ a, Good p P a (moving p a i j) (fixed p a R)) :
    ∀ᶠ q in pos0, ∀ e : ℝ, 0<e →
      Tendsto (partialT p (f 0) i j s q e) Tilt.ends (𝓝 (released p (f 0) i j s q e)) ∧
      released p (f 0) i j s q e = tone v q * projected p i j v q e +
        tone (-v) q * projected p i j (-v) q e + rest p P i j q e := by
  filter_upwards [c.scale.eventually (lt_mem_nhds hR),c.swap.scale.eventually (lt_mem_nhds hR),
      self_mem_nhdsWithin] with q hi hj hq
  intro e he
  have m (a : Bool) := ExchangeDirect.full hp ha hv a ((g a).moving q e he)
  have d : (fun t => original p (f 0) i j s false q e t + original p (f 0) i j s true q e t)
      =ᵐ[volume.restrict (Iio 0)] fun t => moving p false i j q e t * centered p false t q +
        moving p true i j q e t * centered p true t q := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    rw [original_eq h hp ha c hq ht hi hj,original_eq h hp ha c hq ht hi hj]
  have w := ExchangeDirect.release_on ((((m false).1 q hq).add ((m true).1 q hq)).congr d.symm)
  rw [integral_congr_ae d,integral_add ((m false).1 q hq) ((m true).1 q hq),
    ExchangeDirect.integrated_resolve hp ha hv hq (m false),
    ExchangeDirect.integrated_resolve hp ha hv hq (m true)] at w
  unfold released partialT
  rw [w.limUnder_eq]
  refine ⟨w,?_⟩
  simp only [projected,rest,eval,contract]
  ring

include pr in
theorem physical : Ordered p (f 0) i j s R v := by
  have m : 0<p.m := Action.mu_pos p.principal
  have n : v ≠ 0 := by intro t; rw [t] at hv; nlinarith
  have y := good_hard hp ha pr hR c
  have t := resolve_time h hp ha hR c hv y
  have e₀ : Reads (rest p P i j) 0 := by
    simpa only [add_zero] using! (y false).error.add (y true).error
  refine ⟨t.mono (fun _ u e he => (u e he).1), terminal n
    (projected_value hp ha hR hv y)
    (projected_value hp ha hR ((neg_sq v).trans hv) y) e₀ ?_,reads_pair hR hv⟩
  filter_upwards [t] with q d
  filter_upwards [self_mem_nhdsWithin] with e he using (d e he).2

end MWZ.ExchangeGradient
