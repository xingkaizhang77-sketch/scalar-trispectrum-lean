module
public import MWZ.BDOrderBCContour
/-! Squeezed bispectrum. At each positive soft momentum the two
non-derivative cuts share a single counterterm. No single-branch future
finite part is presumed. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.External MWZ.ExchangeSqueezed MWZ.ExchangeArm MWZ.ExchangeGradient
variable {p : Model} {P : Bool → Wave} {q R : ℝ} {i j s : ℝ → Vec}
  {g : Action.Grad} {pot f u : Wave}

def common (p : Model) (N : ℂ) (q : ℝ) (x : ℝ) :=
  N * (ExchangeReference.factor p q * ExchangeReference.residue p * Real.log (-x))

def plainC (p : Model) (B : ℂ) (i j s : ℝ → Vec) (q : ℝ) (a : Bool) (x : ℝ) :=
  (-1/(x:ℂ))^4 * ((p.Λ:ℂ)^2/(I*p.α)) *
    physicalT p B i j s none a ![x] q
def directC (p : Model) (B : ℂ) (i j s : ℝ → Vec) (q : ℝ) :=
  pair (plainC p B i j s q) (common p (normC (i q) (j q)) q)
def slopeC (p : Model) (B : ℂ) (i j s : ℝ → Vec) (q : ℝ) :=
  pair (fun a => original p B i j s a q 0) (fun _ => 0)
def mixC (p : Model) (B : ℂ) (i j s : ℝ → Vec) (q : ℝ) (a : Bool) :=
  one a (surfaceU p B i j s a q 0)

structure Third (p : Model) (B : ℂ) (i j s : ℝ → Vec) (q : ℝ) : Prop where
  direct : Compared (fun e => partialC p B i j s e q) (directC p B i j s q)
    (limUnder pos0 (fun e => readC p B i j s e q))
  gradient : Compared (partialT p B i j s q) (slopeC p B i j s q)
    (limUnder pos0 (released p B i j s q))
  first : ∀ a, Compared (Orders.C.partialU p B i j s q a) (mixC p B i j s q a)
    (limUnder pos0 (partU p B i j s a q))
  second : ∀ a, Compared (Orders.C.partialU p B j i s q a) (mixC p B j i s q a)
    (limUnder pos0 (partU p B j i s a q))

variable (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0)
    (c : Moving R i j s) (hq : 0<q) (hi : 0<mag (i q)) (hj : 0<mag (j q))
include h hp ha c hq hi hj

lemma plainC_lift (a : Bool) :
    Admits a (-mag (i q)+ -mag (j q)) (plainC p (f 0) i j s q a) := by
  have v := (((clock a (ix p.l)).scale (-MWZ.sign a)).lmul
    ((light_f a hi).mul (light_f a hj))).rmul (centered hp ha hq a)
  apply (v.div_time 4).congr
  intro x hx
  have t : (![x] : Times 1) 0<0 := hx
  rw [plainC,physicalT_eq h c _ _ _ hq,t_eq h hp _ _ _ _ _ t hq,
    mul_assoc _ ((p.Λ:ℂ)^2/(I*p.α)),←mul_assoc ((p.Λ:ℂ)^2/(I*p.α)),ExchangeArm.line ha hi hj a hx]
  simp only [Matrix.cons_val_zero]
  ring

lemma gradientC_lift (a : Bool) :
    Admits a (-mag (i q)+ -mag (j q)) (original p (f 0) i j s a q 0) := by
  have v := (((clock a (ix p.l)).scale (MWZ.sign a * coupling p)).lmul
    (across hi hj a (scalar (i q) (j q)))).rmul (centered hp ha hq a)
  apply (v.div_time 4).congr
  intro x hx
  rw [original_eq h hp ha c hq hx hi hj a,moving,ExchangeGradient.hard_eq,Orders.damp_zero,ExchangeGradient.poly]
  ring

lemma mixedC_lift (a : Bool) :
    Admits a (-mag (i q)) (surfaceU p (f 0) i j s a q 0) := by
  have v := ((((exponential a hi).scale (normU p a (mag (i q)) (mag (j q)))).rmul
    (scaledP hp ha hj a)).div_time 2).rmul (centered hp ha hq a)
  apply v.congr
  intro x hx
  rw [surface_eq h hp ha c a hq _ hx hi hj,actualU,ExchangeCarrier.leg,Orders.damp_zero,
    one_mul,ExchangeCarrier.speed]

lemma third (j₀ : Orders.C.Inspection p (f 0) i j s q) :
    Third p (f 0) i j s q := by
  refine ⟨pair_result (C:=common p (normC (i q) (j q)) q) (plainC_lift h hp ha c hq hi hj)
    (by linarith) ?_ j₀.1,pair_result (C:=fun _ => 0)
      (gradientC_lift h hp ha c hq hi hj) (by linarith) ?_ j₀.2.1,fun a =>
      one_result (mixedC_lift h hp ha c hq hi hj a) (neg_lt_zero.mpr hi) ?_ (j₀.2.2.1 a).2,
    fun a => one_result (mixedC_lift h hp ha c.swap hq hj hi a) (neg_lt_zero.mpr hj) ?_ (j₀.2.2.2 a).2⟩
  · intro e T b _ _
    unfold partialC ExchangeDirect.subtract common
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    unfold originalC plainC
    ring
  · intro e T b _ _
    rw [partialT,add_zero]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [ExchangeGradient.original,Orders.damp_zero,one_mul,mul_assoc]
  all_goals
    intro e T b _ _
    unfold Orders.C.partialU
    apply intervalIntegral.integral_congr
    intro x _
    simp only [surfaceU,Orders.damp_zero,one_mul,mul_assoc]

omit hq hi hj in
theorem third_all (hR : 0<R) : ∀ᶠ q in pos0, Third p (f 0) i j s q := by
  filter_upwards [Orders.C.all h hp ha hR c,self_mem_nhdsWithin,c.scale.eventually (lt_mem_nhds hR),
    c.swap.scale.eventually (lt_mem_nhds hR)] with q v l b t using third h hp ha c l b t v

end MWZ.BDOrderBC
