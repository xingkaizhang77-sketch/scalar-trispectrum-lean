module
public import MWZ.CommonBCStable
public import MWZ.CommonBCShared
public import MWZ.ExchangePinchGap
public import MWZ.BDOrderBCLayer
/-! Truncate the charged propagator at the outer vertex's observation
surface. The missing segment has the exact SK source difference. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

variable {F : Bool → Wave} {e : ℝ} {W : Wave} {j : Vec}

def part (p : Model) (k : ℝ) (a : Bool) (x : ℝ) (F : Bool → Wave) (e y : ℝ) :=
  damping e |y| * (vertex p k a x F y / (y:ℂ)^4)

def cut (p : Model) (k : ℝ) (a : Bool) (b : ℝ) (F : Bool → Wave) (x e : ℝ) :=
  ∫ y in Iic b, part p k a x F e y

def limited (p : Model) (k : ℝ) (a : Bool) (b : ℝ) (F : Bool → Wave) (x : ℝ) :=
  limUnder pos0 (cut p k a b F x)

structure Solved (p : Model) (k : ℝ) (a : Bool) (F : Bool → Wave) : Prop where
  inside : ExchangeCharged.Inside p a (fun _ => k) (fun d _ => F d) 0
  gap : ∀ x<0, IntegrableOn (gapWave (leftMode p a k) (F a) (F (!a))) (Ioc x 0)
  regular : Regular a (hard p k a F)

lemma Solved.int (m : Solved p k a F) (hx : x≤b) (hb : b<0) (he : 0<e) :
    IntegrableOn (part p k a x F e) (Iic b) :=
  ((m.inside x (lt_of_le_of_lt hx hb)).1 e he).mono_set (Iic_subset_Iic.mpr hb.le)

lemma Solved.reading (m : Solved p k a F) (hx : x≤b) (hb : b<0) :
    Tendsto (cut p k a b F x) pos0 (𝓝 (hard p k a F x -
      rightMode p a k x * span (leftMode p a k) (F a) (F (!a)) b)) := by
  have d := (m.inside x (lt_of_le_of_lt hx hb)).2
  have u := (weighted_zero (m.gap b hb)).const_mul (rightMode p a k x)
  apply (d.sub u).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have z : (fun y => rightMode p a k x * (damping e |y| *
      gapWave (leftMode p a k) (F a) (F (!a)) y)) =ᵐ[volume.restrict (Ioc b 0)] part p k a x F e := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [part,vertex_after p k a x F (lt_of_le_of_lt hx hy.1)]
    ring
  change (∫ y in Iic (0:ℝ), part p k a x F e y) - _ = _
  rw [← Iic_union_Ioc_eq_Iic hb.le,setIntegral_union (Iic_disjoint_Ioc le_rfl)
    measurableSet_Ioc (m.int hx hb he)
    (((weighted_int (m.gap b hb) he).const_mul _).congr z),
    ← integral_congr_ae z,integral_const_mul,add_sub_cancel_right]
  rfl

lemma Solved.valid (m : Solved p k a F) (hx : x≤b) (hb : b<0) :
    Tendsto (cut p k a b F x) pos0 (𝓝 (limited p k a b F x)) := by
  rw [limited,(m.reading hx hb).limUnder_eq]
  exact m.reading hx hb

lemma Solved.stable (m : Solved p k a F) (hk : 0<k) (w : Regular a W)
    (hp : Physical p P) (ha : p.α≠0) (hj : 0<mag j) (he : 0<e) :
    Stable (fun b x => outer (fun t => W t * limited p k a b F t) e x * centeredAt p j a b x)
      (fun x => outer (fun t => W t * hard p k a F t) e x * Triad.centered p a x (mag j)) := by
  have u := ((w.mul m.regular).good he).soft hp ha hj a
  have l := ((w.mul (regular_mode p a hk)).good he).soft hp ha hj a
  have g := ExchangePinch.span_zero (m.gap (-1) neg_one_lt_zero)
  apply (u.drop_sub g l).congr _ (fun _ _ => rfl)
  intro b hb x hx
  simp only [outer,limited,(m.reading hx hb).limUnder_eq]
  ring

theorem solve (hp : Physical p P) (ha : p.α≠0) (c a : Bool)
    (hk : 0<k) (ht : 0<t) (hi : 0<mag i) (hs : k<t+mag i) :
    Solved p k a (source p c k t i) := by
  obtain ⟨z,s⟩ := stationary hp ha c hk ht hi hs
  have j := glue (fun _ => hk) (z a) (s a) 0
  refine ⟨j.1,(z a).gapInt 0,⟨_,(BDOrderBC.charged_line hp ha c a hk ht hi hs).response.admits⟩,?_⟩
  obtain ⟨B,b⟩ := (z a).bound
  obtain ⟨M,n,w⟩ := field_bound p
  let h := fun _ : ℝ => k
  let f := fun d (_ : ℝ) => source p c k t i d
  refine ⟨B + M*‖leftConst p a h f 0‖ + M*‖rightConst p a h f 0‖,fun y hy => ?_⟩
  have lip := w a _ hk _ hy.2
  have r := mul_le_of_le_one_right n (Real.rpow_le_one
    (neg_pos.mpr hy.2).le (show -y≤1 by linarith [hy.1]) (by norm_num : (0:ℝ)≤3/2))
  change ‖phys p a h f 0 y‖ ≤ _
  rw [(j.2 y hy.2).1]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_right (lip.2.trans r) (norm_nonneg _))
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (b 0 y hy) (mul_le_mul_of_nonneg_right (lip.1.trans r) (norm_nonneg _))

end MWZ.CommonBC
