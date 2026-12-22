module
public import MWZ.CommonTransport
import all MWZ.CommonBCMixed
/-! The defects in the two mixed-current diagrams and in the
derivative contact pair, before integration over the outer time. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged MWZ.BDOrderBC
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.CommonTransport MWZ.BDOrderBC MWZ.ExchangeBox
variable {r R q : ℝ} {U W A : Wave} {j : Vec}
  {K : Mom} {g : Action.Grad} {pot f u : Wave} {i₁ i₂ s : ℝ → Vec}

lemma weightedPiece (_c : Regular a U) (l : Admits a r U) (hr : r<0)
    (m : Admits a 0 W)
    (w : ∀ e, 0<e → IntegrableOn (fun x => outer U e x * W x) (Iio 0))
    (z : Tendsto A future (𝓝 0)) :
    Vanish (fun e b x => A b * (damping e (-x)*(U x*W x/(x:ℂ)^2))) := by
  apply Vanish.atom z ((l.rmul m).div_time 2) hr
  intro e he
  apply (w e he).congr
  filter_upwards with x
  unfold outer
  ring

lemma vanishingMixed (hp : Physical p P) (ha : p.α≠0) (hi : 0<mag i) (hj : 0<mag j)
    (c : Regular a U) (l : Admits a r U) (hr : r<0)
    (w : ∀ x<0, W x = U x * (x:ℂ)^2) :
    Vanish (fun e b x => completeBody p i j a W e x - finiteBody p i j a W e b x) := by
  have y := (Regular.raw hp ha hj a)
  have t := (((regular_mode p (!a) hj).scale (pref p)).flip)
  have h := BDOrderBC.hard_admits hp ha hj a
  have l' : Admits a 0 (fun x => conj (pref p * rightMode p (!a) (mag j) x)) :=
    (Admits.scale (show Admits (!a) 0 (rightMode p (!a) (mag j)) from
      ⟨_,small_mode p (!a) hj⟩) (pref p)).flip
  have s₀ : Admits a 0 (rightMode p a (mag i)) := ⟨_,small_mode p a hi⟩
  have u := (basic_zero p hi a).div_const (softScale p (mag i))
  rw [zero_div] at u
  have m : Tendsto (fun b => conj (CommonBC.tail p (mag j) (!a) b)) future (𝓝 0) := by
    simpa only [map_zero] using! (show Tendsto (fun b => conj (CommonBC.tail p (mag j) (!a) b))
      future (𝓝 (conj (0:ℂ))) from
      continuous_star.continuousAt.tendsto.comp (basic_zero p hj (!a)))
  have T := weightedPiece (c.mul y) (l.rmul h) hr s₀
    (fun _ he => ((c.mul y).good he).contour p a hi) u
  have V := weightedPiece (c.mul t) (l.rmul l') hr s₀
    (fun _ he => ((c.mul t).good he).contour p a hi) u
  have S := weightedPiece (c.mul t) (l.rmul l') hr (BDOrderBC.centered hp ha hi a)
    (fun _ he => (ExchangeDirect.full hp ha (v:=p.m) rfl a ((c.mul t).good he)).1 _ hi) m
  apply ((T.add S).sub (V.scale m)).congr
  intro e _ b hb x hx
  rw [finiteBody,completeBody,reversed_eq hp hj a hx hb,centered_eq hp ha hi a hx hb,
    correction,miss,miss,w _ (hx.trans_lt hb)]
  simp only [map_mul]
  field_simp [ofReal_ne_zero.mpr (hx.trans_lt hb).ne]
  ring

theorem vanishE (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)
    (l : BDOrderBC.OpenLegs K q) (hq : 0<q) (a : Bool) :
    Vanish (fun e b x => ExchangeSurface.wickE p (f 0) K a q e x - commonE p K a q e b x) := by
  have hv (n) : Regular a (termE p K a n) :=
    ((regular_leg a (add_pos l.l l.m)).scale _).mul (regular_pow a n)
  have t : Regular a (kernelE p K a) := ((hv 0).add (hv 1)).add (hv 2)
  have hv' (n) : Admits a (-(mag (K 0)+mag (K 1))) (termE p K a n) :=
    ((exponential a (add_pos l.l l.m)).scale _).rmul (clock_power a n)
  have t' : Admits a (-(mag (K 0)+mag (K 1))) (kernelE p K a) :=
    ((hv' 0).add (hv' 1)).add (hv' 2)
  have y := innerAt h hp ha hq (K:=K) (l.d none) l.m l.r (l.d (some false))
  have z := SoftRetarded.path_limit.neBot
  have d : 0<mag (Triad.ray q) := by rwa [Triad.radial hq]
  apply (vanishingMixed hp ha d l.r t t' (neg_lt_zero.mpr (add_pos l.l l.m))
    (pair_eq p l.l l.m a)).congr
  intro e _ b hb x hxb
  have hx := hxb.trans_lt hb
  apply congrArg (· - commonE p K a q e b x)
  rw [completeBody,Triad.radial hq,ExchangeSurface.wickE,Fintype.sum_bool,Fintype.sum_bool,
    (ExchangeSurface.endpointE y _ _ hx).limUnder_eq,(ExchangeSurface.endpointE y _ _ hx).limUnder_eq]
  ring

theorem vanishU (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)
    (c : ExchangeSqueezed.Moving R i₁ i₂ s) (hq : 0<q)
    (hi : 0<mag (i₁ q)) (hj : 0<mag (i₂ q)) (a : Bool) :
    Vanish (fun e b x => ExchangeSqueezed.surfaceU p (f 0) i₁ i₂ s a q e x -
      commonU p i₁ i₂ s a q e b x) := by
  have z := SoftRetarded.path_limit.neBot
  have d : 0<mag (s q) := by rwa [c.radial q hq]
  have t := (regular_leg a hi).scale (unitU p (mag (i₁ q)) a)
  apply (vanishingMixed hp ha d hj t ((exponential a hi).scale _) (neg_lt_zero.mpr hi)
    (current_eq p hi a)).congr
  intro e _ b hb x hxb
  have hx := hxb.trans_lt hb
  have v := ExchangeSqueezed.contract h hp ha c a hq hx hj
  apply congrArg (· - commonU p i₁ i₂ s a q e b x)
  rw [completeBody,c.radial q hq,currentBase,ExchangeSqueezed.surfaceU,v.2.1.limUnder_eq,
    ExchangeSqueezed.anchor]
  ring

open ExchangeGradient in
theorem vanishG (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)
    (c : ExchangeSqueezed.Moving R i₁ i₂ s) (hq : 0<q)
    (hi : 0<mag (i₁ q)) (hj : 0<mag (i₂ q)) (a : Bool) :
    Vanish (fun e b x => original p (f 0) i₁ i₂ s a q e x - commonG p i₁ i₂ s a q e b x) := by
  have hs : 0<mag (s q) := hq.trans_eq (c.radial q hq).symm
  have l : Admits a 0 (rightMode p a (mag (s q))) := ⟨_,small_mode p a hs⟩
  have t : Admits a (-mag (i₁ q)+ -mag (i₂ q)) (ExchangeGradient.moving p a i₁ i₂ q 0) := by
    apply ((((clock a (ix p.l)).scale (MWZ.sign a * coupling p)).lmul
      (across hi hj a (scalar (i₁ q) (i₂ q)))).div_time 4).congr
    intro x hx
    rw [ExchangeGradient.moving,ExchangeGradient.hard_eq,Orders.damp_zero,ExchangeGradient.poly]
    ring
  have w (e : ℝ) (he : 0<e) : IntegrableOn (fun x => damping e (-x) *
      (ExchangeGradient.moving p a i₁ i₂ q 0 x * rightMode p a (mag (s q)) x)) (Iio 0) := by
    apply ((grad_weight p a (mag (i₁ q)) (mag (i₂ q)) (scalar (i₁ q) (i₂ q)) he).contour p a hs).congr
    filter_upwards with x
    rw [ExchangeGradient.moving,ExchangeGradient.hard_eq,ExchangeGradient.hard_eq,Orders.damp_zero]
    ring
  have v := (basic_zero p hs a).div_const (softScale p (mag (s q)))
  rw [zero_div] at v
  apply (Vanish.atom v (t.rmul l) (by linarith) w).congr
  intro e _ b hb x hx
  rw [original_eq h hp ha c hq (hx.trans_lt hb) hi hj a,commonG,centered_eq hp ha hs a hx hb,
    correction,miss,c.radial q hq,ExchangeGradient.moving,ExchangeGradient.hard_eq,ExchangeGradient.hard_eq,Orders.damp_zero]
  ring

end MWZ.CommonBC
