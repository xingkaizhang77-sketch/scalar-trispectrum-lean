module
public import MWZ.ExchangePinchRetarded
public import MWZ.ExchangePinchDefinitions
public import MWZ.ExchangeChargedLocalC
/-! Apply the retarded criterion to (b) and to either placement of
(c), keeping the complete unexpanded third heavy line. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangePinch
open MWZ.ExchangeCarrier MWZ.ExchangeAbel MWZ.ExchangeCharged
open MWZ.External MWZ.Window

variable {p : Model} {P : Bool → Wave} {a : Bool} {r t : ℝ} {i : Vec}
  (hp : Physical p P) (ha : p.α≠0) (hr : 0<r) (ht : 0<t) (hi : 0<mag i) (hs : r<t+mag i)

lemma scale_one (hr : 0<r) : Scales (fun _ => r) (fun _ => 1) :=
  ⟨⟨tendsto_const_nhds,tendsto_const_nhds⟩,r,max r 1,hr,
    fun _ => ⟨le_rfl,le_max_left _ _,by simp⟩⟩

include hr in
lemma right_guard (p : Model) (a : Bool) :
    Guard (fun x => exp (speed a*r*x) * rightMode p a r x) := by
  obtain ⟨A,B,c,d⟩ := right_pair p a
  let U := fun t : ℝ => rightMode p a 1 t - exp (speed a*t)*(A*(t:ℂ)+B)
  obtain ⟨L,_,f⟩ := to_uniform c d hr
  have u : Guard (fun x => 1*exp (speed a*r*x) * U (r*x)) := by
    apply rest_guard (term_reg c hr a r 1) (C:=L/r)
    intro x hx
    simp only [one_mul,norm_mul,mul_assoc (speed a),← ofReal_mul r x,speed_im]
    rw [le_div_iff₀ hr,mul_assoc,show -x*r= -(r*x) by ring]
    exact f (r*x) (by nlinarith)
  let w := speed a*r+speed a*r
  have hw : w.re=0 := by cases a <;> simp [w,speed,Dyson.branchSign]
  have j : w≠0 := by
    rw [show w = speed a * ↑(r+r) by unfold w;rw [ofReal_add,mul_add]]
    exact mul_ne_zero (by cases a <;> simp [speed,Dyson.branchSign])
      (ofReal_ne_zero.mpr (add_pos hr hr).ne')
  have g := ((mono_guard 1 (z:=0) le_rfl hw j).scale (A*r)).add
    ((mono_guard 0 (z:=0) le_rfl hw j).scale B)
  apply ((g.add u).scale (SoftRetarded.scale r)⁻¹).change
  intro x hx
  have m := (Action.mu_pos p.principal).ne'
  have b := SoftRetarded.heavy (BD.Schlafli.vacuum hr m)
    (BD.Schlafli.vacuum zero_lt_one m) m (neg hx)
  have k : rightMode p a 1 (r*x) = SoftRetarded.scale r * rightMode p a r x := by
    cases a
    · exact b.1
    · exact b.2
  have n : SoftRetarded.scale r ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hr.ne'))
  simp only [U,pw,w,k,add_mul,exp_add,Bulk.power,cpow_zero,pow_one,pow_zero,ofReal_mul,mul_assoc]
  field_simp
  ring_nf

include hp ha hr ht hi hs
lemma active (a b c : Bool) :
    Both (L p a (fun _ => r)) (R p a (fun _ => r)) (freqAt (fun _ => r) a)
      (fun _ => ExchangeCharged.source p c r t i b) := by
  obtain ⟨_,g⟩ := moving_free p a (h:=fun _ => r) (fun _ => hr) tendsto_const_nhds
  have m := strong g (freq_at a (r:=fun _ => r) tendsto_const_nhds)
    (phase_twist b (r:=fun _ => t) (y:=fun _ => mag i) tendsto_const_nhds tendsto_const_nhds)
    (fun _ => separation b hr hs) (separated a b hr hs)
  cases c
  · exact sourceB p b tendsto_const_nhds tendsto_const_nhds ht tendsto_const_nhds hi m
  have w := m.profile (scale_one hi) tendsto_const_nhds hp ha (j:=2) le_rfl
  apply (w.scale (N:=fun _ => multiplier p t (mag i)) tendsto_const_nhds).change
  intro q x hx
  simp only [ExchangeCharged.source,ite_true,raw_eq hp hi b hx,feed,multiplier,vel,
    Dyson.leg,Bulk.external,light,plane,ExchangeSqueezed.phase_eq]
  ring

def line (p : Model) (c : Bool) (r t : ℝ) (i : Vec) (a : Bool) :=
  hard p r a (ExchangeCharged.source p c r t i)

theorem hard_guard (a c : Bool) :
    Guard (fun x => exp (speed a*r*x)*line p c r t i a x) := by
  obtain ⟨j,s⟩ := stationary hp ha c hr ht hi hs
  let F := fun b (_ : ℝ) => ExchangeCharged.source p c r t i b
  have k := (glue (fun _ => hr) (j a) (s a) 0).2
  apply ((active hp ha hr ht hi hs a a c).guard.add
    ((right_guard hr p a).scale (freeConst p a (fun _ => r) F 0))).change
  intro x hx
  change _ = exp _ * phys p a (fun _ => r) F 0 x
  rw [(k x (neg hx)).2,Wedge]
  simp only [F,L,R,freqAt]
  ring

end MWZ.ExchangePinch
