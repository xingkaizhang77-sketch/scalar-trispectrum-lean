module
public import MWZ.ExchangeChargedLocalC
public import MWZ.ExchangePinchDefinitions
/-! Weighted integrals of the charged source after the outer Green identity. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier
variable {p : Model} {P : Bool → Wave} {F : Wave} {v r t e : ℝ} {i : Vec}

def HasMoments (G : ℝ → Wave) :=
  ∀ n : ℕ, ∀ z w : ℂ, 0<w.re → IntegrableOn (ExchangeAbel.entry n z w (G 0)) (Iic (-1))

lemma stableMoments {w : Wave} (hw : Phase w) : Stable HasMoments w where
  add {F G} f g n z u h := by
    apply ((f n z u h).add (g n z u h)).congr
    exact .of_forall fun t => by simp [ExchangeAbel.entry,mul_add,add_div]
  change {F G} f h n z u e := by
    apply (f n z u e).congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [ExchangeAbel.entry,ExchangeAbel.entry,h _ _ (neg ht)]
  rest {F B} f n z u e := by
    have h : Growth (F 0) 0 B := by
      refine ⟨f.regular 0,?_,?_⟩
      · have k := f.small 0 (-1) le_rfl;simpa using (norm_nonneg _).trans (by simpa using k : ‖F 0 (-1)‖≤B)
      intro t ht
      rw [Real.rpow_zero,mul_one]
      exact (le_mul_of_one_le_right (norm_nonneg _) (by linarith : 1≤ -t)).trans (f.small _ _ ht)
    exact h.integrable n z e
  basis {u N} _ _ j n z k h := by
    have j' := low_const.integrable (n+j) (z+u)
      (show 0<(k+w 0).re by rw [add_re,hw.1,add_zero];exact h)
    apply (j'.const_mul (N 0)).congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    simp only [ExchangeAbel.entry,pw,add_mul k,exp_add,Bulk.power,pow_add,
      cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr (neg ht)).ne')]
    ring

lemma moments (hp : Physical p P) (ha : p.α≠0) (c b : Bool)
    (_hr : 0<r) (ht : 0<t) (hi : 0<mag i) :
    HasMoments (fun _ => source p c r t i b) := by
  have g := stableMoments (phase_twist (r:=fun _ => t) (y:=fun _ => mag i)
    b tendsto_const_nhds tendsto_const_nhds)
  cases c
  · exact sourceB (h:=fun _ => r) (t:=fun _ => t) (u:=fun _ => mag i) p b tendsto_const_nhds
      tendsto_const_nhds ht tendsto_const_nhds hi g
  let N := multiplier p t (mag i)
  have h : Scales (fun _ => mag i) (fun _ => N) :=
    ⟨⟨tendsto_const_nhds,tendsto_const_nhds⟩,mag i,max (mag i) ‖N‖,hi,
      fun q => ⟨le_rfl,le_max_left _ _,le_max_right _ _⟩⟩
  apply g.change (g.profile h tendsto_const_nhds hp ha (j:=2) le_rfl)
  intro q x hx
  have l : -I * t * Dyson.branchSign b = speed b * t := by unfold speed;ring
  simp only [source,ite_true,raw_eq hp hi _ hx,feed,N,multiplier,vel,Dyson.leg,
    Bulk.external,light,plane,l]
  ring

lemma rhs_past (a : Bool) (r v : ℝ) (f : HasMoments (fun _ => F)) (he : 0<e) :
    IntegrableOn (fun x => damping e (-x) *
      Clock.rhs (Bulk.power (Δ v)) (Dyson.leg r a).f F x) (Iic (-1)) := by
  let w := (e:ℂ) + speed a*r
  have h : 0<w.re := by cases a <;> simpa [w,speed,Dyson.branchSign] using he
  let b := I*r*Dyson.branchSign a
  have k n := f n (Δ v) w h
  apply (((k 0).add ((k 1).const_mul (b-e))).sub ((k 2).const_mul ((e:ℂ)*b)) |>.const_mul
    (extNorm r)).congr
  filter_upwards with x
  have j : w * x = ↑e * (x:ℂ) + -I * r * Dyson.branchSign a * x := by unfold w speed;ring
  simp only [ExchangeAbel.entry,pw,j,exp_add,damping,ofReal_neg,Clock.rhs,Dyson.leg,
    Bulk.external,light,plane,Pi.add_apply,Pi.sub_apply,b]
  ring

end MWZ.ExchangeCharged
