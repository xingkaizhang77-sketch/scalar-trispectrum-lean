module
public import MWZ.StripMeasure
/-! Identify the full singular term including all branch weights. Its coefficient is independent of h. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Strip
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded
open MWZ.Span MWZ.Wedge
variable (p : Model) {i j k l : Vec} (hi : 0<mag i) (hj : 0<mag j) (q : Bool)
    {a e : ℝ} (ha : a<0) (eq : mag i = mag j) (he : 0<e) (he' : e≤1)
    (hk : 0<mag k) (hl : 0<mag l) (s : Signs 1)

open MWZ.Order
def integral (k l : Vec) (e : ℝ) (x : ℝ × ℝ) :=
  ∫ y, Tilt.tilt e (Even.mask (Even.bare p q k l) 0 true) s y *
      (Even.stripKernel p q hi hj ha (x.1*y 0,x.1*x.2) / diameter x.1)
        ∂Window.base (window (Even.R a x)) 1

lemma chart (k l : Vec) (e : ℝ) {x : ℝ × ℝ} (hx : 0<x.1 ∧ x.2<0) (g : a<x.1*x.2) :
    Mean.cycle p q x.1 * integral p hi hj q ha s k l e x =
      measured p hi hj q ha s k l e x := by
  let F := fun t => late p q s k l e t *
    (Even.stripKernel p q hi hj ha (x.1*t,x.1*x.2) / diameter x.1)
  have y (z : Times 1) : (![z 0] : Times 1) = z := by funext i;fin_cases i;rfl
  have w := Split.one (Even.R a x) F
  have ea : (Even.R a x).a = a / x.1 ∧ (Even.R a x).b = x.2 := by
    rw [Even.R,Wedge.window_eq ha hx.2,back,dite_eq_left hx.1]
    exact ⟨rfl,rfl⟩
  have d : (Even.R a x).a ≤ (Even.R a x).b := by
    rw [ea.1,ea.2]
    exact (div_le_iff₀' hx.1).mpr g.le
  conv_rhs at w => rw [window,Dyson.Chart.integral _ d]
  change (∫ z, F (z 0) ∂Window.base (window (Even.R a x)) 1) =
    ∫ t in (Even.R a x).a..(Even.R a x).b, weightTime t * F t at w
  rw [ea.1,ea.2] at w
  simp only [F,late,y] at w
  rw [integral,w,← intervalIntegral.integral_const_mul,measured]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [integr,late,kernel]
  ring

def full (i j k l : Vec) (e b : ℝ) :=
  coeff p q ![true] i j k l e b + coeff p q ![false] i j k l e b

include hk hl he he' eq in
lemma sum_signs :
    Tendsto (fun x : ℝ × ℝ => Mean.cycle p q x.1 * Even.stripRow p q hi hj ha k l e x -
        diameter x.1 * full p q i j k l e x.2) joint (𝓝 0) := by
  have m := (each p hi hj q ha eq he he' hk hl ![true]).add
    (each p hi hj q ha eq he he' hk hl ![false])
  rw [add_zero] at m
  apply m.congr'
  filter_upwards [start,both.eventually (Ioo_mem_nhdsLT ha)] with x hx v
  simp only [Even.stripRow,against,Window.Late.splitSigns,Window.Late.emptySigns,Fintype.sum_bool,
    full,← chart p hi hj q ha _ k l e hx v.1,integral,diameter]
  rw [mul_add (Mean.cycle _ _ _),mul_add ((x.1:ℂ)^(3/2:ℂ))]
  rw [sub_add_sub_comm]
  rfl

variable {K : Mom} (h0 : 0<mag (K 0)) (h1 : 0<mag (K 1))
    (h2 : 0<mag (K 2)) (h3 : 0<mag (K 3)) (al : mag (K 0)=mag (K 1))
def allSigns (K : Mom) (e b : ℝ) := ∑ q, full p q (K 0) (K 1) (K 2) (K 3) e b

lemma diameter_eq {h : ℝ} (hh : 0<h) :
    (h:ℂ)^(9/2:ℂ) * diameter h = (h:ℂ)^6 := by
  rw [diameter,← cpow_add _ _ (ofReal_ne_zero.mpr hh.ne'),
    show (9/2:ℂ) + 3/2 = ((6:ℕ):ℂ) by norm_num,cpow_natCast]

include h0 h1 h2 h3 al he he' ha in
theorem sixth :
    Tendsto (fun x : ℝ × ℝ =>
      (Even.strip p K a e x.2 x.1 - (x.1:ℂ)^6 * allSigns p K e x.2) /
        (x.1:ℂ)^(9/2:ℂ)) joint (𝓝 0) := by
  have m := tendsto_finsetSum Finset.univ fun q _ => sum_signs p h0 h1 q ha al he he' h2 h3
  simp only [Finset.sum_const_zero] at m
  apply m.congr'
  filter_upwards [start] with x hx
  have n : (x.1:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hx.1.ne'))
  simp only [Even.strip,dite_eq_left h0,dite_eq_left h1,dite_eq_left ha,allSigns,
    Finset.sum_sub_distrib,← Finset.mul_sum,← diameter_eq hx.1,mul_assoc,← mul_sub,
    mul_div_cancel_left₀ _ n]

end MWZ.Strip
