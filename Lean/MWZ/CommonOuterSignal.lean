module
public import MWZ.CommonOuterDirect
/-! Exact surface offsets, before and after the external-leg factors.
The two tones are not set equal to their absolute values. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonOuter
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded MWZ.ExchangeCharged MWZ.CommonBC MWZ.FiniteCollapsed
set_option maxHeartbeats 1000000
variable {p : Model} {a : Bool} {k e t b x : ℝ} {U V Y : Wave} {N : ℂ}

open MWZ.Attach (cycle)
open MWZ.BDOrderBC
open MWZ.ExchangeSingle (total)
open MWZ.GeneralB (frame)
open MWZ.ExchangeSqueezed (Moving)
open MWZ.BoundaryAgreement Clock.Bulk.SK
variable {D : Central.Data} {X : ℝ → Mom} {i j s : ℝ → Vec} {R : ℝ}

def offsetB (D : Central.Data) (p : Model) (Z : ℝ → Mom) (q : ℝ) :=
  Triangle.norm (D.x/total D) (D.y/total D) (D.z/total D) *
    adjust p q (ExchangeDirect.constantAt (cycle (cycle (Z q))))
def offsetC (p : Model) (i j : ℝ → Vec) (q : ℝ) :=
  adjust p q (ExchangeArm.normC (i q) (j q))

theorem offB (p : Model) (m : GeneralB.Path D X s) :
    Tendsto (offsetB D p (frame X s)) pos0 (𝓝 0) := by
  obtain ⟨a,b,c,_⟩ := Clock.Paper.hard_ratios D.hx D.hy D.hz
  have t := m.frames
  have k := adjust_zero p (((ExchangeLate.normMoves a t.third).mul
    (ExchangeLate.normMoves b t.first)).mul (ExchangeLate.normMoves c t.second))
  have v := k.const_mul (Triangle.norm (D.x/total D) (D.y/total D) (D.z/total D))
  rw [mul_zero] at v
  exact v

theorem offC (p : Model) (hr : 0<R) (c : Moving R i j s) :
    Tendsto (offsetC p i j) pos0 (𝓝 0) :=
  adjust_zero p ((ExchangeLate.normMoves hr c.scale).mul (ExchangeLate.normMoves hr c.swap.scale))

lemma turn_zero (l : ℝ) {V : Wave} (h : Tendsto V pos0 (𝓝 0)) :
    Tendsto (fun q => tone l q * V q) pos0 (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have z := h.norm
  rw [norm_zero] at z
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  simp [tone,ix,norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp hq)]

def observedB (D : Central.Data) (p : Model) (Z : ℝ → Mom) (q : ℝ) :=
  ExchangeSingle.prefactor D p * (tone p.l q * (valB D p Z q - offsetB D p Z q)).re

def observedC (p : Model) (i j s : ℝ → Vec) (q : ℝ) :=
  let V := tone p.l q * (ExchangeGradient.amplitude p * (valC p p.BG i j s q - offsetC p i j q))
  V + conj V

theorem newB (m : GeneralB.Path D X s) (h : Single D p (frame X s)) {K : Mom} (k : Central.route D K) :
    Tendsto (fun q => observedB D p (frame X s) q - q^(3/2:ℝ) *
      (Central.B (General.setR D (total D*q)) p K).re) pos0 (𝓝 0) := by
  have z := ((continuous_re.tendsto 0).comp (turn_zero p.l (offB p m))).const_mul (ExchangeSingle.prefactor D p)
  have v := (h.append K k).sub z
  rw [zero_re,mul_zero,sub_zero] at v
  apply v.congr
  intro q
  simp only [Function.comp_apply,observedB,readFourth,mul_sub,sub_re]
  ring

theorem newC (hr : 0<R) (c : Moving R i j s) (h : Squeezed p R i j s) :
    Tendsto (fun q => observedC p i j s q -
      ↑(q^(3/2:ℝ) * TeX.squeezedFinite p.α p.Λ p.c p.l p.m (mag (i q)) (mag (j q)) q))
      pos0 (𝓝 0) := by
  have v := (offC p hr c).const_mul (ExchangeGradient.amplitude p)
  rw [mul_zero] at v
  have z := turn_zero p.l v
  have w := h.running.sub (z.add (continuous_star.continuousAt.tendsto.comp z))
  simp only [star_zero,add_zero,sub_zero] at w
  apply w.congr
  intro q
  simp only [observedC,readThird,tone,Function.comp_apply,mul_sub,map_sub,starRingEnd_apply]
  ring

end MWZ.CommonOuter
