module
public import MWZ.ExchangeSqueezedPathEnds
public import MWZ.ExchangeCarrierMode
public import MWZ.ExchangeBoxInner

/-! Contract the second mixing of Appendix C at each nonzero soft
momentum. The original Wick integrand, the shifted insertion and the
exact charged response use the same physical hard momentum. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.ExchangeBox MWZ.ExchangeArm
open Clock.Bulk.SoftRetarded

def mixRows (p : Model) (B : ℂ) (i j s : ℝ → Vec) (q : ℝ) (a : Bool) (x : ℝ)
    (z b : Bool) (y : ℝ) :=
  Attach.extract p (fun k => rawU p B (i k) (j k) (s k) true z ![a,b] ![x,y])
    (fun k => Split.mixed p (i k) (j k) true z ![a,b] ![x,y] *
      Attach.initial p a x) q

def anchor (p : Model) (i : Vec) (a : Bool) (x q : ℝ) :=
  ins p .current a x * Window.external i true a x * centered p a x q

def normU (p : Model) (a : Bool) (r y : ℝ) :=
  -MWZ.sign a * Bulk.cubic (Attach.d p) p.l * (r:ℂ)^2 * extNorm r *
    conj (SoftRetarded.dilation y p.l)

def surfaceU (p : Model) (B : ℂ) (i j s : ℝ → Vec) (a : Bool) (q e x : ℝ) :=
  InIn.damping e (-x) * (-1/(x:ℂ))^4 * ((p.Λ:ℂ)^2/(I*p.α)) *
    limUnder endFilter (fun w => Attach.rawHard w (mixRows p B i j s q a x) true)

def actualU (p : Model) (P : Bool → Wave) (i j : ℝ → Vec) (a : Bool) (q : ℝ) :=
  ExchangeCarrier.leg P a (mag (i q)) (mag (j q)) (normU p a (mag (i q)) (mag (j q)))

def fixedU (p : Model) (P : Bool → Wave) (R : ℝ) (a : Bool) :=
  ExchangeCarrier.leg P a R R (normU p a R R)

variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave}
  {i j s : ℝ → Vec} {R q x : ℝ}
  (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0) (hR : 0<R)
  (c : Moving R i j s)

lemma rows_eq (p : Model) (B : ℂ) (i j s : ℝ → Vec) (q x y : ℝ) (a z : Bool) :
    physicalU p B i j s z a ![x,y] q = ∑ b, mixRows p B i j s q a x z b y := rfl

include h hp ha c in
theorem contract (a : Bool) (hq : 0<q) (hx : x<0) (hj : 0<mag (j q)) :
    HardRead p (j q) a x (mixRows p (f 0) i j s q a x) (anchor p (i q) a x q) := by
  apply hard_read hp ha hj hx
  have hpr : pref p ≠ 0 :=
    div_ne_zero (ofReal_ne_zero.mpr ha) (ofReal_ne_zero.mpr p.scale_pos.ne')
  intro z b y _
  have t : mixRows p (f 0) i j s q a x z b y =
      Split.mixed p (i q) (j q) true z ![a,b] ![x,y] * centered p a x q := by
    let m := Split.mixed p (i q) (j q) true z ![a,b] ![x,y]
    let F := fun k => rawU p (f 0) (i k) (j k) (s k) true z ![a,b] ![x,y]
    have r : ∀ w, F q w = m * Attach.endline p a x q w := by
      intro w
      rw [show F q w = _ from reduceU h (hq.trans_eq (c.radial q hq).symm) hj true (i q)
        z ![a,b] ![x,y] w]
      exact congrArg (m * ·) (radial_line p a x hq (c.radial q hq) w)
    exact peel_eq hp hx hq a m F r
  rw [t]
  have k : prop p (j q) ![a,b] ![x,y] 0 1 = Attach.link p (j q) a b x y := rfl
  simp only [Split.mixed,k,anchor,Attach.weight,Matrix.cons_val_zero,Matrix.cons_val_one]
  field_simp

include h hp ha c in
theorem surface_eq (a : Bool) (hq : 0<q) (e : ℝ) (hx : x<0)
    (hi : 0<mag (i q)) (hj : 0<mag (j q)) :
    surfaceU p (f 0) i j s a q e x = actualU p P i j a q e x * centered p a x q := by
  have := path_limit.neBot
  rw [surfaceU,(contract h hp ha c a hq hx hj).2.1.limUnder_eq,
    (line_limit hp hj a hx).2,anchor,Attach.current_weight p _ rfl hi a hx]
  have n := ofReal_ne_zero.mpr ha
  have l := ofReal_ne_zero.mpr p.scale_pos.ne'
  have k := ofReal_ne_zero.mpr hx.ne
  simp only [actualU,ExchangeCarrier.leg,normU,Attach.current,vel,Dyson.leg,Bulk.external,
    light,plane,rescale,pref,map_mul,map_div₀,conj_ofReal]
  field_simp

end MWZ.ExchangeSqueezed
