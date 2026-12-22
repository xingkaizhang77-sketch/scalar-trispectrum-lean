module
public import MWZ.ExchangePinchMoments
public import MWZ.ExchangePinchFuture
/-! The derivatives of the real-time regulator vanish after removal.
The use of the full charged response here keeps all homogeneous terms. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangePinch
open MWZ.Window (Model Vec mag)
open MWZ.External MWZ.ExchangeCarrier MWZ.Spectrum
open MWZ.ExchangeCharged (hard)
open MWZ.ExchangeSqueezed (D D' defect adjusted companion weighted regulator)
variable {p : Model} {P F : Bool → Wave} {R v x : ℝ} {a : Bool} {V : Wave}
  (s : Setup p P R F) (hv : v^2=p.m^2)

open MWZ.ExchangeSqueezed (mollify times Admits phase_eq weighted_zero)

structure HardTest (U Y : Wave) : Prop where
  x1 : Test (mollify (times U))
  x2 : Test (mollify (times (times U)))
  y0 : Test (mollify Y)
  y1 : Test (mollify (times Y))
  y2 : Test (mollify (times (times Y)))

variable {U Y : Wave} {e : ℝ}

lemma base_L (p : Model) (F : Bool → Wave) (R v : ℝ) (a : Bool)
    (e t : ℝ) (ht : t<0) (j : ℕ) :
    (-(R:ℂ)^2 * extNorm R)*row v j (switched p F R a) e t =
    exp (e*t)*((t:ℂ)^j*Lone p F R v a t) := by
  simp only [row,switched,Lone,lhs,Dyson.leg,Bulk.external,light,
    plane,phase_eq]
  field_simp [ofReal_ne_zero.mpr ht.ne]

lemma base_X (p : Model) (F : Bool → Wave) (R v : ℝ) (a : Bool)
    (e t : ℝ) (ht : t<0) (j : ℕ) :
    extNorm R*row v j (switched p F R a) e t +
      (extNorm R*I*R*Dyson.branchSign a)*row v (j+1) (switched p F R a) e t =
    exp (e*t)*((t:ℂ)^(j+1)*Xone p F R v a t) := by
  simp only [row,switched,Xone,Dyson.leg,Bulk.external,light,
    plane,phase_eq,pow_add,pow_one]
  field_simp [ofReal_ne_zero.mpr ht.ne]

include s in
lemma hard_test (v : ℝ) : HardTest (X p F R v) (L p F R v) := by
  have g (a : Bool) {j : ℕ} (hj : j≤2) := signal_test s a v hj
  have u (a : Bool) {j : ℕ} (hj : j≤1) :=
    ((g a (j:=j) (by omega)).scale (extNorm R)).add
      ((g a (j:=j+1) (by omega)).scale (extNorm R * I * R * Dyson.branchSign a))
  have y (a : Bool) {j : ℕ} (hj : j≤2) := (g a hj).scale (-(R:ℂ)^2*extNorm R)
  constructor
  · apply ((u true (j:=0) (by decide)).sub (u false (j:=0) (by decide))).change
    intro e t ht
    rw [base_X p F R v true e t ht,base_X p F R v false e t ht]
    unfold X times mollify
    ring
  · apply ((u true (j:=1) le_rfl).sub (u false (j:=1) le_rfl)).change
    intro e t ht
    rw [base_X p F R v true e t ht,base_X p F R v false e t ht]
    unfold X times mollify
    ring
  · apply ((y true (j:=0) (by decide)).sub (y false (j:=0) (by decide))).change
    intro e t ht
    rw [base_L p F R v true e t ht,base_L p F R v false e t ht]
    unfold L mollify
    ring
  · apply ((y true (j:=1) (by decide)).sub (y false (j:=1) (by decide))).change
    intro e t ht
    rw [base_L p F R v true e t ht,base_L p F R v false e t ht]
    unfold L times mollify
    ring
  · apply ((y true (j:=2) le_rfl).sub (y false (j:=2) le_rfl)).change
    intro e t ht
    rw [base_L p F R v true e t ht,base_L p F R v false e t ht]
    unfold L times mollify
    ring

lemma HardTest.vanish (h : HardTest U Y) (z : ℂ) : Admits (defect z U Y) 0 := by
  have a := h.x1.vanish
  have b := h.x2.vanish
  have c := h.y2.vanish
  have d : Tendsto (fun e : ℝ => (e:ℂ)) pos0 (𝓝 0) := by
    simpa using continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0))
  have g := (((a.scale (tendsto_const_nhds (x:=2*z-1))).add (b.scale d)).sub
    (c.scale (tendsto_const_nhds (x:=(2:ℂ))))).scale (tendsto_const_nhds (x:=(-1:ℂ)))
  simp only [mul_zero,zero_add,sub_zero] at g
  apply g.change
  intro e t _
  unfold defect D' mollify times
  ring

lemma HardTest.integrable (h : HardTest U Y) (he : 0<e) :
    IntegrableOn (fun t => D e t*Y t) (Iio 0) := by
  have a := h.y0
  have b := h.y1
  apply ((a.int e he).sub ((b.int e he).const_mul (e:ℂ))).congr
  filter_upwards with t
  simp only [D,InIn.damping,ofReal_neg,mollify,times,Pi.sub_apply]
  ring_nf

lemma HardTest.past (h : HardTest U Y) (z : ℂ) (he : 0<e) :
    Tendsto (fun t => D e t * U t) atBot (𝓝 0) ∧
    Tendsto (companion z U Y e) atBot (𝓝 0) := by
  have a := h.x1.past e he
  have b := h.x2.past e he
  have c := h.y1.past e he
  have d := h.y2.past e he
  have u : Tendsto (fun x : ℝ => ((x:ℂ)⁻¹)) atBot (𝓝 0) := by
    simpa only [Function.comp_def,ofReal_inv,ofReal_zero] using
      continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atBot_zero (𝕜:=ℝ))
  have k : Tendsto (fun t => D e t * U t) atBot (𝓝 0) := by
    have q := (a.mul u).sub (a.const_mul (e:ℂ))
    rw [mul_zero,mul_zero,sub_zero] at q
    apply q.congr'
    filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
    simp only [D,InIn.damping,ofReal_neg,mollify,times]
    field_simp [ofReal_ne_zero.mpr ht.ne]
    ring
  refine ⟨k,?_⟩
  have q := ((k.const_mul (2*z-3)).sub
    ((c.sub (d.const_mul (e:ℂ))).const_mul 2)).sub (b.const_mul (2*(e:ℂ)^2))
  simp only [mul_zero,sub_zero] at q
  apply q.congr
  intro t
  simp only [companion,D,D',InIn.damping,ofReal_neg,mollify,times]
  ring_nf

include s hv in
theorem green_read (he : 0<e)
    (i : IntegrableOn (fun t => D e t*W R v F t) (Iio 0)) :
    -2*Δ v*(∫ t in Iio (0:ℝ), D e t*L p F R v t) =
    (∫ t in Iio (0:ℝ), D e t*W R v F t) -
      ∫ t in Iio (0:ℝ), defect (Δ v) (X p F R v) (L p F R v) e t := by
  obtain ⟨A,g⟩ := sk_flux s hv e
  have f := hard_test s v
  obtain ⟨a,b⟩ := f.past (Δ v) he
  obtain ⟨l,m⟩ := future_pair s v e
  have k := (f.integrable he).const_mul (-2*Δ v)
  have j := (f.vanish (Δ v)).int e he
  have r := weighted_zero (continuous_pair s v e) (fun _ ht => (g _ ht).1)
    (fun _ ht => (g _ ht).2) a b l m ((k.sub i).add j)
  simp only [ExchangeSqueezed.weighted] at r
  rw [integral_add (k.sub' i) j,integral_sub k i,integral_const_mul] at r
  linear_combination r

end MWZ.ExchangePinch
