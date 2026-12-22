module
public import MWZ.ExchangeGradientAlgebra
public import MWZ.ExchangeDirectSplit

/-! Both derivative terms of the Wick sum are evaluated along the
conserving three-leg path. Their hard factors are a polynomial of
degrees two through four multiplying a nonzero Fourier frequency. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeGradient
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.ExchangeAbel MWZ.ExchangeLate MWZ.ExchangeSqueezed
open MWZ.ExchangeArm (t_eq)

def coupling (p : Model) := 2*(1-(p.c:ℂ))*conj p.BG/(p.α:ℂ)

def freqH (a : Bool) (r y : ℝ) := -(grad a r + grad a y)

def hard (p : Model) (a : Bool) (r y : ℝ) (d : ℂ) (e x : ℝ) :=
  let k := freqH a r y
  (-MWZ.sign a * coupling p * (extNorm r * extNorm y)) *
    (d * test p 2 k e x + d * (grad a r + grad a y) * test p 3 k e x +
    (d * (grad a r * grad a y) + (r:ℂ)^2 * (y:ℂ)^2) * test p 4 k e x)

def moving (p : Model) (a : Bool) (i j : ℝ → Vec) (q : ℝ) :=
  hard p a (mag (i q)) (mag (j q)) (scalar (i q) (j q))

def fixed (p : Model) (a : Bool) (R : ℝ) := hard p a R R (-(R:ℂ)^2)

def poly (a : Bool) (r y : ℝ) (d : ℂ) :=
  Bulk.cross (Dyson.leg r a) (Dyson.leg y a) d

variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave}
  {i j s : ℝ → Vec} {R q x e v : ℝ}

lemma good_hard (hp : Physical p P) (ha : p.α ≠ 0) (pr : Prepared p P)
    (hR : 0<R) (c : Moving R i j s) (a : Bool) :
    Good p P a (moving p a i j) (fixed p a R) := by
  have dr := c.scale
  have dy := c.swap.scale
  let K := fun q => freqH a (mag (i q)) (mag (j q))
  have dk : Tendsto K pos0 (𝓝 (freqH a R R)) :=
    ((gradMoves dr a).add (gradMoves dy a)).neg
  have hK : ∀ q, (K q).re=0 := by
    intro q;cases a <;> simp [K,freqH,ExchangeLate.grad,Dyson.branchSign]
  have hi : (freqH a R R).re=0 := by cases a <;> simp [freqH,ExchangeLate.grad,Dyson.branchSign]
  have hk : freqH a R R ≠ 0 := by
    intro h
    have b := congrArg Complex.im h
    cases a <;> simp [freqH,ExchangeLate.grad,Dyson.branchSign] at b <;> linarith
  have hd : Tendsto (fun q => (scalar (i q) (j q):ℂ)) pos0 (𝓝 (-(R:ℂ)^2)) := by
    have j := c.dot (u:=ray R) (v:= -ray R) (radial hR)
      ((mag_flip _).trans (radial hR)) (add_neg_cancel _)
    rw [Attach.dot_eq,add_neg_cancel,mag_flip,radial hR,show mag (0:Vec) = 0 by simp [mag,scalar],
      show Bulk.dot R R 0 = -(R:ℂ)^2 by simp [Bulk.dot];ring] at j
    exact j
  have t (n : ℕ) (hn : 2≤n) := good hp ha pr a hn hK dk hk hi
  have l := (t 2 le_rfl).scale hd
  have m := (t 3 (by decide)).scale (hd.mul ((gradMoves dr a).add (gradMoves dy a)))
  have b := (t 4 (by decide)).scale ((hd.mul ((gradMoves dr a).mul (gradMoves dy a))).add
    ((dr.ofReal.pow 2).mul (dy.ofReal.pow 2)))
  exact ((l.add hp ha m).add hp ha b).scale
    (((normMoves hR dr).mul (normMoves hR dy)).const_mul (-MWZ.sign a * coupling p))

lemma hard_eq (p : Model) (a : Bool) (r y e x : ℝ) (d : ℂ) :
    hard p a r y d e x = InIn.damping e (-x) * (-1/(x:ℂ))^4 * MWZ.sign a *
      coupling p * Bulk.power (ix p.l) x * poly a r y d x := by
  simp only [hard,test,poly,Bulk.cross,InIn.contraction,freqH,neg_add,add_mul,
    exp_add,ExchangeLate.grad,Dyson.leg,Bulk.external,Bulk.light,plane,neg_mul]
  ring

def original (p : Model) (B : ℂ) (i j s : ℝ → Vec) (a : Bool) (q e x : ℝ) :=
  InIn.damping e (-x) * (-1/(x:ℂ))^4 * ((p.Λ:ℂ)^2/(I*p.α)) *
    (physicalT p B i j s (some false) a ![x] q + physicalT p B i j s (some true) a ![x] q)

lemma original_eq (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0)
    (c : Moving R i j s) (hq : 0<q) (hx : x<0)
    (hi : 0<mag (i q)) (hj : 0<mag (j q)) (a : Bool) :
    original p (f 0) i j s a q e x = moving p a i j q e x * centered p a x q := by
  have y : (![x] : Times 1) 0 < 0 := hx
  rw [original,physicalT_eq h c _ _ _ hq,physicalT_eq h c _ _ _ hq,
    t_eq h hp _ _ _ _ _ y hq,t_eq h hp _ _ _ _ _ y hq,moving,hard_eq]
  have dn := ofReal_ne_zero.mpr ha
  have z := ofReal_ne_zero.mpr p.scale_pos.ne'
  simp [Split.direct,ins,Window.factor,Window.charge,timeFlag,Attach.light _ hi,Attach.light _ hj,
    Attach.slope _ hi _ hx,Attach.slope _ hj _ hx,Link.phase_eq _ _ hx,Window.fac,coupling,poly,
    Bulk.cross,InIn.contraction]
  field_simp
  ring
end MWZ.ExchangeGradient
