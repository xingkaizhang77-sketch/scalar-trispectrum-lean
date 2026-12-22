module
public import MWZ.ShoreCombine
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Dilation removes the two endpoint backgrounds before taking either limit. No background coefficient enters the observable. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge

variable (p : Model) (r : ℝ) (F : ℝ → Wave) (A : Wedge.Amps) (L B : Wave)

def cut (x : ℝ × ℝ) :=
  F x.2 x.1 - (x.1:ℂ)^3 * L x.2 - Strip.moment (B x.2) x.1
def inspect : Shape :=
  Strip.adjust r (fun x => Join.measured p r (F x.2) x.1)

lemma clean :
    Strip.adjust r (fun x => Join.measured p r (fun h => cut F L B (h,x.2)) x.1) =ᶠ[Wedge.joint]
      inspect p r F := by
  filter_upwards [Wedge.start] with x hx
  simp only [inspect,Strip.adjust,cut,Wedge.linear p r (fun t => F x.2 t -
    (t:ℂ)^3 * L x.2) (Strip.moment (B x.2)),Even.remove_cubic,mul_sub,
    Strip.scale_moment p r _ hx.1]
  ring

theorem readout (g : Good (fun x => cut F L B x / (x.1:ℂ)^(9/2:ℂ) - Wedge.synthesis p A x.1)) :
    Inner.finishes (inspect p r F) ∧
    Tendsto (inspect p r F) Wedge.joint (𝓝 (Wedge.group p A r)) := by
  let J : Wave := fun h => (h:ℂ)^(9/2:ℂ) * Wedge.synthesis p A h
  have j : ∀ h : ℝ, 0<h → (h:ℂ)^(9/2:ℂ) ≠ 0 :=
    fun _ hh => cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hh.ne'))
  constructor
  · have k : Inner.finishes (cut F L B) := by
      unfold Inner.finishes
      filter_upwards [g.fixed,self_mem_nhdsWithin] with h gh hh
      apply ((gh.add (Inner.constant (Wedge.synthesis p A h))).scale ((h:ℂ)^(9/2:ℂ))).same
      filter_upwards with b
      rw [sub_add_cancel,mul_div_cancel₀ _ (j _ (mem_Ioi.mp hh))]
    exact ((Inner.measurement p r k).adjust r).congr (clean p r F L B)
  have u : Tendsto (Join.measured p r J) pos0 (𝓝 (Wedge.group p A r)) := by
    apply Wedge.extract p A r J 0
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [J,mul_zero,sub_zero,mul_div_cancel_left₀ _ (j _ (mem_Ioi.mp hh)),sub_self]
  have a : Tendsto (fun x : ℝ × ℝ => (cut F L B x - J x.1) / (x.1:ℂ)^(9/2:ℂ))
      Wedge.joint (𝓝 0) := by
    apply g.near.congr'
    filter_upwards [Wedge.start] with x hx
    simp only [J,sub_div,mul_div_cancel_left₀ _ (j _ hx.1)]
  have m := (Wedge.compare_read p r (fun b h => cut F L B (h,b)) (fun _ => J) a).add
    (u.comp Wedge.ht)
  simp only [Function.comp_apply,sub_add_cancel,zero_add] at m
  exact (Strip.stable r m).congr' (clean p r F L B)

theorem successive (g : Good (fun x => cut F L B x / (x.1:ℂ)^(9/2:ℂ) - Wedge.synthesis p A x.1)) :
    Tendsto (fun h => limUnder future (fun b => inspect p r F (h,b))) pos0 (𝓝 (Wedge.group p A r)) := by
  have z := readout p r F A L B g
  apply Wedge.iterated z.2
  filter_upwards [z.1] with h d using d.out
end MWZ.Shore
