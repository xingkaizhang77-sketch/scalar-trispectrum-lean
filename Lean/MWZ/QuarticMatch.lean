module
public import MWZ.QuarticCompare
/-! Use the same momentum ratio as the paper, including its external envelope, before adding the conjugate. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}

open MWZ.FiniteCollapsed
variable {g : Action.Grad} {pot f u : Wave} (h : EOM p g pot f u)
    (hl : 0<p.l) {i : ℝ → Vec} {j : Vec} (hi : ∀ k:ℝ, 0<k → mag (i k)=k)
    (hj : mag j=1)

def term (p : Model) (z : ℂ) (i : ℝ → Vec) (j : Vec) (k : ℝ) (b : Bool) :=
  (k:ℂ)^(9/2:ℂ) * tone (p.l+index p.m (!b)) k * result p z i j (index p.m (!b))

lemma carrier (hk : 0<k) (v : ℝ) :
    R p k * tone v k = (↑(k^(3/2:ℝ)):ℂ) * tone (p.l+v) k := by
  rw [R,External.scale p hk,tone,tone,mul_assoc,
    ←cpow_add _ _ (ofReal_ne_zero.mpr hk.ne')]
  simp [ix,add_mul]

lemma scale_mode (hk : 0<k) (b : Bool) :
    Trace.mode p (Span.change ref k) b =
    (k:ℂ)^(9/2:ℂ) * tone (p.l+index p.m (!b)) k * Trace.mode p ref b := by
  have r : mag (Span.change ref k 3) = 1/k := by
    change mag (Mean.up k (ref 3)) = _
    rw [Mean.size hk,lengths.2]
  have s : mag (Span.change ref k 1) = 1 := lengths.1
  have z : Flux.envelope (1/k) = (k:ℂ)^(9/2:ℂ) := by
    rw [Flux.envelope,ofReal_div,div_cpow_ofReal_nonneg zero_le_one hk.le,
      ofReal_one,one_cpow,cpow_neg,one_div,inv_inv]
  rw [Trace.mode,Trace.mode,r,s,lengths.1,lengths.2,div_one,div_one,z,
    ← Flux.ratio hk one_pos,Flux.index_not,←sub_eq_add_neg,tone]
  simp only [Flux.envelope,ofReal_one,one_cpow]
  ring

include h hl hi hj
theorem scaled (hk : 0<k) (b : Bool) (ha : p.α≠0) :
    Trace.mode p (Span.change ref k) b =
      ratio p (index p.m (!b)) * term p (f 0) i j k b := by
  rw [scale_mode hk b,gap h hl hi hj b ha,term]
  ring

theorem not_multiple (hk : 0<k) (b : Bool) (ha : p.α≠0) (hc : 0<p.c) (hn : p.c<1)
    (x : ℝ) : Trace.mode p (Span.change ref k) b ≠ x * term p (f 0) i j k b := by
  rw [scaled h hl hi hj hk b ha,term,from_wick h hl hi hj (Flux.index_sq (!b) p)]
  have m (w : ℂ) : (k:ℂ)^w ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hk.ne'))
  exact fun e => not_real p _ hl hc hn x
    (mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (m _) (m _)) (survives p hl ha hc.ne' b)) e)
end MWZ.Quartic
