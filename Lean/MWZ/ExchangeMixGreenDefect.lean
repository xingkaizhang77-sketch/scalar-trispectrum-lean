module
public import MWZ.ExchangeMixGreenMoment
public import MWZ.ExchangeMixGreenEnds
/-! The derivative of the early switch has no residual finite part.
The bound is obtained before reattaching any soft coefficients. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window (Model)
open MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.ExchangeCarrier

def mollify (F : Wave) (e t : ℝ) := exp (e*t)*F t
def times (F : Wave) (t : ℝ) := (t:ℂ)*F t
def Cx (p : Model) (R : ℝ) := extNorm R * conj (SoftRetarded.dilation R p.l)

structure HardTest (U Y : Wave) : Prop where
  x1 : FullTest (mollify (times U))
  x2 : FullTest (mollify (times (times U)))
  y0 : FullTest (mollify Y)
  y1 : FullTest (mollify (times Y))
  y2 : FullTest (mollify (times (times Y)))

variable {p : Model} {P : Bool → Wave} {R v e : ℝ} {U Y : Wave}
  (hp : Physical p P) (ha : p.α ≠ 0) (hR : 0<R)

lemma phase_eq (a : Bool) (R : ℝ) : -I*R*Dyson.branchSign a = speed a * R := by
  unfold speed
  ring

lemma base_L (p : Model) (P : Bool → Wave) (R v : ℝ) (a : Bool)
    (e t : ℝ) (ht : t<0) (j : ℕ) :
    (-(R:ℂ)^2 * Cx p R)*signalMom P R v a j e t =
    exp (e*t)*((t:ℂ)^j*Lone p P R v a t) := by
  simp only [signalMom,amp,feed,Lone,lhs,G,SoftRetarded.rescale,Cx,Dyson.leg,Bulk.external,light,
    plane,phase_eq,map_mul]
  field_simp [ofReal_ne_zero.mpr ht.ne]

lemma base_X (p : Model) (P : Bool → Wave) (R v : ℝ) (a : Bool)
    (e t : ℝ) (ht : t<0) (j : ℕ) :
    Cx p R*signalMom P R v a j e t +
      (Cx p R*I*R*Dyson.branchSign a)*signalMom P R v a (j+1) e t =
    exp (e*t)*((t:ℂ)^(j+1)*Xone p P R v a t) := by
  simp only [signalMom,amp,feed,Xone,G,SoftRetarded.rescale,Cx,Dyson.leg,Bulk.external,light,
    plane,phase_eq,map_mul,pow_add,pow_one]
  field_simp [ofReal_ne_zero.mpr ht.ne]

include hp ha hR in
lemma hard_test (v : ℝ) : HardTest (X p P R v) (L p P R v) := by
  have g (a : Bool) {j : ℕ} (hj : j≤2) := signal_test hp ha hR a v hj
  have u (a : Bool) {j : ℕ} (hj : j≤1) :=
    ((g a (j:=j) (by omega)).scale (Cx p R)).add
      ((g a (j:=j+1) (by omega)).scale (Cx p R * I * R * Dyson.branchSign a))
  have y (a : Bool) {j : ℕ} (hj : j≤2) := (g a hj).scale (-(R:ℂ)^2*Cx p R)
  constructor
  · apply ((u true (j:=0) (by decide)).sub (u false (j:=0) (by decide))).change
    intro e t ht
    rw [base_X p P R v true e t ht,base_X p P R v false e t ht]
    unfold X times mollify
    ring
  · apply ((u true (j:=1) le_rfl).sub (u false (j:=1) le_rfl)).change
    intro e t ht
    rw [base_X p P R v true e t ht,base_X p P R v false e t ht]
    unfold X times mollify
    ring
  · apply ((y true (j:=0) (by decide)).sub (y false (j:=0) (by decide))).change
    intro e t ht
    rw [base_L p P R v true e t ht,base_L p P R v false e t ht]
    unfold L mollify
    ring
  · apply ((y true (j:=1) (by decide)).sub (y false (j:=1) (by decide))).change
    intro e t ht
    rw [base_L p P R v true e t ht,base_L p P R v false e t ht]
    unfold L times mollify
    ring
  · apply ((y true (j:=2) le_rfl).sub (y false (j:=2) le_rfl)).change
    intro e t ht
    rw [base_L p P R v true e t ht,base_L p P R v false e t ht]
    unfold L times mollify
    ring

lemma HardTest.vanish (h : HardTest U Y) (z : ℂ) : Admits (defect z U Y) 0 := by
  obtain ⟨_,a⟩ := h.x1.read
  obtain ⟨_,b⟩ := h.x2.read
  obtain ⟨_,c⟩ := h.y2.read
  have d : Tendsto (fun e : ℝ => (e:ℂ)) pos0 (𝓝 0) := by
    simpa using continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0))
  have g := (((a.scale (tendsto_const_nhds (x:=2*z-1))).add (b.scale d)).sub
    (c.scale (tendsto_const_nhds (x:=(2:ℂ))))).scale (d.pow 2).neg
  rw [zero_pow (by decide : 2≠0),neg_zero,zero_mul] at g
  apply g.change
  intro e t _
  unfold defect D' mollify times
  ring

lemma HardTest.integrable (h : HardTest U Y) (he : 0<e) :
    IntegrableOn (fun t => D e t*Y t) (Iio 0) := by
  obtain ⟨_,a⟩ := h.y0.read
  obtain ⟨_,b⟩ := h.y1.read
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

end MWZ.ExchangeSqueezed
