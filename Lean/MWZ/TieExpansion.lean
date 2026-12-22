module
public import MWZ.TieRegroup
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Hard-scale asymptotics of the entire local channel, with unequal SK weights and all ordered terms. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable (W : Cutoffs) (p : Model) (K : Mom) (hl : 0<mag (K 1)) (eq : mag (K 0)=mag (K 1))
    (hm : 0<mag (K 2)) (hn : 0<mag (K 3)) {δ h : ℝ} (hd : 0<δ) (hh : 0<h)
variable (hz : K 0+K 1=0) (hp : 0<p.l)

def modes (δ : ℝ) : Wedge.Amps := fun q i =>
  Join.packet p i (Common.arm p (K 1) q) * Join.right W p q i δ (K 2) (K 3)

include hl eq hm hn hz hp in
lemma individual (q i : Bool) :
    Tendsto (fun h : ℝ =>
      Join.packet p i (shifted p hl eq q (h*W.b)) *
        latter p (!q) (!i) (h*W.b) (δ/h) (Mean.up h (K 2)) (Mean.up h (K 3)) /
          (h:ℂ)^(9/2:ℂ) - wave p q i h * modes W p K δ q i) pos0 (𝓝 0) := by
  have m := (((packet_future p hl eq q hz hp i).comp (Mean.towards W.hb)).mul_const
    (Join.right W p q i δ (K 2) (K 3))).sub_const (modes W p K δ q i)
  unfold modes at m
  rw [sub_self] at m
  have u := m.norm
  rw [norm_zero] at u
  apply squeeze_zero_norm' _ u
  filter_upwards [self_mem_nhdsWithin] with h hx
  have g := mem_Ioi.mp hx
  have t : (h:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr g.ne'))
  rw [shifted_right W p q hm hn i g,Join.normPhase,mul_assoc ((h:ℂ)^(9/2:ℂ)),
    mul_left_comm,mul_div_cancel_left₀ _ t,mul_left_comm,← mul_sub,norm_mul,
    Spectrum.unit p q i g,one_mul]
  exact le_rfl

include hm hn hd hz hp in
theorem expansion :
    Tendsto (fun h : ℝ =>
      (OpenEnd.result p (Span.change K h) hl eq (h*W.b) (δ/h) - (h:ℂ)^3 * Tilt.leading p K W δ) /
        (h:ℂ)^(9/2:ℂ) - Wedge.synthesis p (modes W p K δ) h) pos0 (𝓝 0) := by
  have m := (tendsto_finsetSum Finset.univ fun q _ => tendsto_finsetSum Finset.univ fun i _ =>
    individual W p K hl eq hm hn (δ:=δ) hz hp q i).add
    (tendsto_finsetSum Finset.univ fun q _ => tendsto_finsetSum Finset.univ fun z _ =>
      after W hd p hl eq q hm hn z)
  simp only [Finset.sum_const_zero,add_zero] at m
  apply m.congr'
  filter_upwards [self_mem_nhdsWithin] with h hx
  rw [exact_all W p K hl eq hm hn hd (mem_Ioi.mp hx),add_sub_cancel_right]
  simp only [pieces,error,Wedge.synthesis,add_div,Finset.sum_div,Finset.sum_sub_distrib]
  abel

end MWZ.Tie

