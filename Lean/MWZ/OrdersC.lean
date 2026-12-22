module
public import MWZ.OrdersInner
public import MWZ.OrdersDirect
public import MWZ.ExchangeSqueezedPathCombined

/-! Appendix C. The counterterm belongs to the sum of the two physical
branches. At a fixed soft modulus both placements of the hard mixing
are kept, each at its actual momentum. -/
open Complex Filter MeasureTheory Set Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.C
open MWZ.Spectrum MWZ.Triad MWZ.Window MWZ.External SoftRetarded
open MWZ.ExchangeSqueezed MWZ.ExchangeArm MWZ.ExchangeGradient
variable {p : Model} {P : Bool → Wave} {q R : ℝ} {i j s : ℝ → Vec}
  {g : Action.Grad} {pot f u : Wave}
  (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0)
  (hR : 0<R) (c : Moving R i j s)

def partialU (p : Model) (B : ℂ) (i j s : ℝ → Vec) (q : ℝ) (a : Bool) : Field :=
  fun e w => ∫ x in w.1..w.2, surfaceU p B i j s a q e x

def HasU (p : Model) (B : ℂ) (i j s : ℝ → Vec) (q : ℝ) (a : Bool) : Prop :=
  (∀ x, x<0 → Ribbon (fun w => Attach.rawHard w (mixRows p B i j s q a x) true)
    (limUnder endFilter (fun w => Attach.rawHard w (mixRows p B i j s q a x) true))) ∧
  Proven (partialU p B i j s q a) (limUnder pos0 (partU p B i j s a q))

include h hp ha hR c
theorem mixed_arm (a : Bool) : ∀ᶠ q in pos0, HasU p (f 0) i j s q a := by
  obtain ⟨_,_,y⟩ := partU_verified h hp ha hR c (v:=p.m) rfl a
  filter_upwards [y.1,(mixed_result hp ha hR c a).integrable,self_mem_nhdsWithin,
    c.scale.eventually (lt_mem_nhds hR),c.swap.scale.eventually (lt_mem_nhds hR)]
    with q v r hq hi hj
  have := path_limit.neBot
  constructor
  · intro x hx
    have w := ExchangeSqueezed.contract h hp ha c a hq hx hj
    rw [w.2.1.limUnder_eq]
    exact arm hj hx w
  apply ordinary (W:=surfaceU p (f 0) i j s a q) _ _ v
  · intro e t _
    simp only [surfaceU,damp_zero,one_mul,mul_assoc]
  intro e he
  apply ((r e he).1 q hq).congr
  filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
  exact (surface_eq h hp ha c a hq e ht hi hj).symm

theorem slope : ∀ᶠ q in pos0, Proven (partialT p (f 0) i j s q)
    (limUnder pos0 (released p (f 0) i j s q)) := by
  have pr := ExchangeAbel.prepared hp ha
  have b := ExchangeGradient.physical h hp ha pr hR c (v:=p.m) rfl
  have r := good_hard hp ha pr hR c
  filter_upwards [b.1,b.2.1.1,c.scale.eventually (lt_mem_nhds hR),
    c.swap.scale.eventually (lt_mem_nhds hR),self_mem_nhdsWithin] with q g t hi hj hq
  let W := fun e x => ExchangeGradient.original p (f 0) i j s false q e x +
    ExchangeGradient.original p (f 0) i j s true q e x
  have a (e : ℝ) (he : 0<e) : IntegrableOn (W e) (Iio 0) := by
    have m (a : Bool) := ExchangeDirect.full hp ha (v:=p.m) rfl a ((r a).moving q e he)
    apply (((m false).1 q hq).add ((m true).1 q hq)).congr
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    simp only [W,Pi.add_apply,original_eq h hp ha c hq hx hi hj]
  have j : Tendsto (fun e => ∫ t in Iio (0:ℝ), W e t) pos0
      (𝓝 (limUnder pos0 (released p (f 0) i j s q))) := by
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    exact tendsto_nhds_unique (g e he) (ExchangeDirect.release_on (a e he))
  apply ordinary (W:=W) _ a j
  intro e x _
  simp only [W,ExchangeGradient.original,damp_zero,one_mul,mul_assoc,mul_add]

theorem plain : ∀ᶠ q in pos0, Proven (fun e => partialC p (f 0) i j s e q)
    (limUnder pos0 (fun e => readC p (f 0) i j s e q)) := by
  have pr := ExchangeAbel.prepared hp ha
  have b := limitC h hp ha hR c (v:=p.m) rfl
    (fun b => ExchangeLate.two_whole hp ha pr b hR hR c.scale c.swap.scale)
  filter_upwards [b.2.1,c.scale.eventually (lt_mem_nhds hR),
    c.swap.scale.eventually (lt_mem_nhds hR),self_mem_nhdsWithin]
    with q g hi hj hq using appendixC h hp ha c hq hi hj g

def Inspection (p : Model) (B : ℂ) (i j s : ℝ → Vec) (q : ℝ) : Prop :=
  Proven (fun e => partialC p B i j s e q)
    (limUnder pos0 (fun e => readC p B i j s e q)) ∧
  Proven (partialT p B i j s q) (limUnder pos0 (released p B i j s q)) ∧
  (∀ a, HasU p B i j s q a) ∧ (∀ a, HasU p B j i s q a)

theorem all : ∀ᶠ q in pos0, Inspection p (f 0) i j s q :=
  (plain h hp ha hR c).and ((slope h hp ha hR c).and
    ((eventually_all.mpr (mixed_arm h hp ha hR c)).and
      (eventually_all.mpr (mixed_arm h hp ha hR c.swap))))

end MWZ.Orders.C
