module
public import MWZ.ExchangeSqueezedPathWholeBase

/-! Exact interval gluing at nonzero q before taking either limit. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeLate
open MWZ.Spectrum MWZ.ExchangeAbel
open MWZ.Window (Model)
open MWZ.External (Physical)
open Clock.Bulk.SoftRetarded

variable {p : Model} {P : Bool → Wave} {a : Bool} {M : ℝ → ℝ → Wave}
  {H : ℝ → Wave} {S : ℝ → ℂ}

lemma attachRead (hp : Physical p P) (ha : p.α ≠ 0)
    (m : ∀ q e : ℝ, 0<e → ExchangeDirect.Measured p a p.m (M q e))
    (fixed : ∀ᶠ q in pos0, Tests (M q) (M q 0))
    (varying : Tests (fun q => M q 0) (H 0))
    (past : Early p P a M S) :
    Reads (fun q e => ∫ t in Iio (0:ℝ), M q e t * softError p.l p.m p.c (P a) q t) 0 ∧
    ∀ w, Reads (fun q e => ∫ t in Iio (0:ℝ), M q e t * Attach.wave p w t)
      (S w + interval (H 0) (Attach.wave p w)) := by
  constructor
  · have close : Reads (fun q e => interval (M q e) (softError p.l p.m p.c (P a) q)) 0 := by
      refine ⟨_,?_,late_soft hp a varying⟩
      obtain ⟨A,hA,d⟩ := gentle hp a
      obtain ⟨_,c⟩ := soft_growth hp a
      filter_upwards [self_mem_nhdsWithin,fixed] with q hq d₀
      exact vary d₀ ⟨(c.growth q hq).cont,A,hA,d q hq⟩
    have r := past.error.add close
    rw [add_zero] at r
    apply r.congr
    filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [self_mem_nhdsWithin] with e he using glue (error_integrable hp ha hq (m q e he))
  intro w
  have close : Reads (fun q e => interval (M q e) (Attach.wave p w))
      (interval (H 0) (Attach.wave p w)) :=
    ⟨fun q => interval (M q 0) (Attach.wave p w),fixed.mono (fun _ d => vary d (wave p w)),
      vary varying (wave p w)⟩
  apply ((past.coeff w).add close).congr
  filter_upwards with q
  filter_upwards [self_mem_nhdsWithin] with e he using glue ((m q e he).2.1 w)

theorem join (hp : Physical p P) (ha : p.α ≠ 0)
    (m : ∀ q e : ℝ, 0<e → ExchangeDirect.Measured p a p.m (M q e))
    (m₀ : ∀ e : ℝ, 0<e → ExchangeDirect.Measured p a p.m (H e))
    (fixed : ∀ᶠ q in pos0, Tests (M q) (M q 0))
    (varying : Tests (fun q => M q 0) (H 0))
    (f₀ : Tests H (H 0)) (v₀ : Tests (fun _ => H 0) (H 0))
    (past : Early p P a M S) (past₀ : Early p P a (fun _ => H) S) :
    Whole p P a H M := by
  have b := attachRead (H:=H) hp ha m fixed varying past
  have c := attachRead (H:=H) (M:=fun _ => H) hp ha (fun _ => m₀) (.of_forall fun _ => f₀) v₀ past₀
  refine ⟨b.1,fun w => ?_⟩
  simpa only [sub_self] using (b.2 w).sub (c.2 w)

lemma epsMoves : Tendsto (fun q => q) pos0 (𝓝 0) := nhdsWithin_le_nhds

lemma epsSign : ∀ᶠ q in pos0, 0≤q := by
  filter_upwards [self_mem_nhdsWithin] with q hq using (show 0<q from hq).le

end MWZ.ExchangeLate
