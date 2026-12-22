module
public import MWZ.OrdersMoment
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Axis
open MWZ.Spectrum MWZ.Window
open MWZ.Orders.Sector (tilt_limit bar)
set_option maxHeartbeats 1300000
variable (P Q : InIn.End) {j : ℂ} (w : ℝ)

def raw (j : ℂ) : Field := fun e W =>
  (∫ x in -W.2..-W.1, P.k j e x) + P.ct (-W.2)
def lateTerm (j : ℂ) (e r : ℝ) :=
  InIn.boundary w (tilt j e) (-r) - ((-r:ℝ):ℂ)^(s w)

lemma lower (j : ℂ) :
    Proven (fun e W => lateTerm w j e W.2) 0 := by
  apply Timed (g:=fun _ => 0) (u:=fun r => InIn.boundary w j (-r) - ((-r:ℝ):ℂ)^(s w))
  · exact fun _ _ => (InIn.small _ _).comp neg_of_future
  · exact tendsto_const_nhds
  · intro r _
    have u : Continuous (fun z => InIn.boundary w z (-r)) := by unfold InIn.boundary;fun_prop
    exact (u.continuousAt.tendsto.comp (tilt_limit j)).sub_const _
  exact (InIn.small _ _).comp neg_of_future

lemma upper (hj : InIn.branch j) :
    Proven (fun e W => InIn.boundary w (tilt j e) (-W.1)) 0 := by
  refine earlier (f:=fun e => InIn.boundary w (tilt j e)) (g:=fun _ => 0) ?_ tendsto_const_nhds
  exact fun _ he => InIn.big _ (by simpa [tilt,(side hj).1] using he)

lemma finite (a b : ℝ) (ha : 0<a) (hb : 0<b) (j : ℂ) (e : ℝ) :
    IntervalIntegrable (P.k j e) volume a b := by
  have h : ContinuousOn (InIn.M (s P.w) (tilt j e)) (uIcc a b) :=
    (Mcont _ _).mono (General.uIcc_subset_Ioi ha hb)
  apply ContinuousOn.intervalIntegrable
  exact (continuousOn_const.mul (h.mul (by unfold InIn.leg;fun_prop))).add
    (continuousOn_const.mul (h.mul (by fun_prop)))

lemma split (j : ℂ) (e T r : ℝ) (hT : T< -1) (hr : -1<r) (hn : r<0) :
    let z := tilt j e
    let A := monomial (s P.w+2) j e (T,r)
    let B := monomial (s P.w+2+1) j e (T,r)
    let C := monomial (s P.w+2+1+1) j e (T,r)
    raw P j e (T,r) =
      P.u * ((s P.w)⁻¹ * (InIn.boundary P.w z (-T) - lateTerm P.w j e r + z^2 * A) +
        ((1/4:ℂ) * (z^2 * A))) +
      (P.v/4) * (A + z*B + (1/2:ℂ) * (z^2*C)) := by
  let z := tilt j e
  have he : 0< -r := neg_pos.mpr hn
  have ht : 0< -T := by linarith
  have im (y : ℂ) : IntervalIntegrable (InIn.M y z) volume (-r) (-T) :=
    ((Mcont y z).mono (General.uIcc_subset_Ioi he ht)).intervalIntegrable
  have v : IntervalIntegrable (InIn.vertex P.w InIn.leg z) volume (-r) (-T) :=
    (im _).mul_continuousOn (by unfold InIn.leg;fun_prop)
  have d : IntervalIntegrable (InIn.diff P.w z) volume (-r) (-T) :=
    (im _).mul_continuousOn (by fun_prop)
  have g : (∫ x in -r..-T, InIn.diff P.w z x) =
      ((∫ x in -r..-T, InIn.M (s P.w+2) z x) +
        z*(∫ x in -r..-T, InIn.M (s P.w+2+1) z x) +
        z^2/2*(∫ x in -r..-T, InIn.M (s P.w+2+1+1) z x))/4 := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (im _) ((im _).const_mul _),
      ← intervalIntegral.integral_add ((im _).add ((im _).const_mul _)) ((im _).const_mul _),
      ← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x hx
    have h' := mem_Ioi.mp (General.uIcc_subset_Ioi he ht hx)
    simp only [InIn.diff, show s P.w+2=s P.w+1+1 by ring, succM _ _ _ h']
    ring
  have t := split_fp P.w InIn.leg (1/4) 0 z (by intro; unfold InIn.leg;ring) he
    (show -r≤ -T by linarith)
  dsimp only [raw,InIn.End.k,InIn.End.ct,monomial,lateTerm]
  rw [intervalIntegral.integral_add (v.const_mul _) (d.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,g]
  unfold InIn.fp at t
  unfold z at t ⊢
  linear_combination P.u * t

lemma hard (hj : InIn.branch j) :
    Proven (raw P j) (P.answer j) := by
  have a := moment (y:=s P.w+2) (by norm_num [s,ix]) hj
  have b := moment (y:=s P.w+2+1) (by norm_num [s,ix]) hj
  have c := moment (y:=s P.w+2+1+1) (by norm_num [s,ix]) hj
  have z := switchedOnly (tilt_limit j)
  have z₂ := switchedOnly ((tilt_limit j).pow 2)
  have l := (((((upper P.w hj).sub (lower P.w j)).add (z₂.mul a)).scale ((s P.w)⁻¹)).add
    ((z₂.mul a).scale (1/4))).scale P.u
  have k := ((a.add (z.mul b)).add ((z₂.mul c).scale (1/2))).scale (P.v/4)
  have g := (l.add k).congr (G:=raw P j) (fun e _ T r a b c => (split P j e T r a b c).symm)
  exact linkedValue g (P.evaluate j hj) (by intro e r _ _; simp only [raw,diagonal,neg_neg,End.raw])

end MWZ.Orders.Axis
