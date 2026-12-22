module
public import MWZ.CommonBCWickBase
/-! The three-leg Wick entries are integrated up to b before
removing the common past time of the leaves. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.Triad (ray radial)
open MWZ.ExchangeBox (bridge pairBase)
open MWZ.BDOrderBC (lightD lightC OpenLegs)
variable {q y e : ℝ} {K : Mom} {g : Action.Grad} {pot f U : Wave}
  {A : ℂ} {F : Cutoffs → ℂ} {j s : Vec}

def stripT (p : Model) (B : ℂ) (i j s : Vec) (a : Bool) (x : ℝ) (z : Option Bool) (w : Cutoffs) :=
  strip p s a x (Split.direct p i j true z ![a] ![x]) (rawT p B i j s true z ![a] ![x] w)

def stripU (p : Model) (B : ℂ) (i j s : Vec) (a : Bool) (x : ℝ) (w : Cutoffs) :=
  Attach.rawHard w (fun z d y => strip p s a x (Split.mixed p i j true z ![a,d] ![x,y])
    (rawU p B i j s true z ![a,d] ![x,y] w)) true

def normThree (p : Model) := (p.Λ:ℂ)^2/(I*p.α)

variable (h : EOM p g pot f U) (hp : Physical p P) (ha : p.α≠0)
  (hi : 0<mag i) (hj : 0<mag j) (hs : 0<mag s) (a : Bool) (hx : x≤b) (hb : b<0)
include h hp hs hx hb

lemma endT (z : Option Bool) : WickEnd b (stripT p (f 0) i j s a x z)
    (Split.direct p i j true z ![a] ![x] * centeredAt p s a b x) := by
  apply ((leaf_end hp hs a hx hb).scale _).congr
  intro w
  rw [stripT,reduceT h hs,Bool.not_true,Matrix.cons_val_zero,Matrix.cons_val_zero,strip_eq hp hs a (hx.trans_lt hb)]

include hj in
lemma endU : WickEnd b (stripU p (f 0) i j s a x)
    (ins p .current a x * Window.external i true a x * centeredAt p s a b x *
      reversedAt p j a b x) := by
  apply (((leaf_end hp hs a hx hb).scale _).mul (back_end hp hj a hx hb)).congr
  intro w
  refine Eq.symm (pair_contract p a x j w _ ?_)
  intro z d y
  rw [reduceU h hs hj,Bool.not_true,Matrix.cons_val_zero,Matrix.cons_val_zero,strip_eq hp hs a (hx.trans_lt hb)]
  have k : prop p j ![a,d] ![x,y] 0 1 = Attach.link p j a d x y := rfl
  simp only [Split.mixed,k,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

include hi hj ha in
lemma endPlain : WickEnd b (fun w => normThree p * stripT p (f 0) i j s a x none w)
    (lightC p a i j x * centeredAt p s a b x) := by
  have r := (endT h hp hs a hx hb (i:=i) (j:=j) none).scale (normThree p)
  rw [←mul_assoc,normThree,ExchangeArm.line ha hi hj a (hx.trans_lt hb)] at r
  exact r

include hi hj ha in
lemma endGrad (e : ℝ) : WickEnd b (fun w => damping e (-x) * (-1/(x:ℂ))^4 * normThree p *
      (stripT p (f 0) i j s a x (some false) w + stripT p (f 0) i j s a x (some true) w))
    (ExchangeGradient.hard p a (mag i) (mag j) (scalar i j) e x * centeredAt p s a b x) := by
  have r := ((endT h hp hs a hx hb (i:=i) (j:=j) (some false)).add
    (endT h hp hs a hx hb (i:=i) (j:=j) (some true))).scale
      (damping e (-x) * (-1/(x:ℂ))^4 * normThree p)
  rw [show ExchangeGradient.hard p a (mag i) (mag j) (scalar i j) e x * centeredAt p s a b x =
      damping e (-x) * (-1/(x:ℂ))^4 * normThree p *
        (Split.direct p i j true (some false) ![a] ![x] * centeredAt p s a b x +
          Split.direct p i j true (some true) ![a] ![x] * centeredAt p s a b x) by
        rw [ExchangeGradient.hard_eq]
        have dn := ofReal_ne_zero.mpr ha
        have z := ofReal_ne_zero.mpr p.scale_pos.ne'
        have ht := hx.trans_lt hb
        simp [normThree,Split.direct,ins,Window.factor,Window.charge,timeFlag,
          Attach.light _ hi,Attach.light _ hj,Attach.slope _ hi _ ht,Attach.slope _ hj _ ht,
          Link.phase_eq _ _ ht,Window.fac,ExchangeGradient.coupling,ExchangeGradient.poly,
          Bulk.cross,InIn.contraction]
        field_simp
        ring]
  exact r

omit h hp hs hx hb
structure WickC (p : Model) (B : ℂ) (i j s : ℝ → Vec) (q : ℝ) : Prop where
  plain : ∀ a b x, x≤b → b<0 →
    WickEnd b (fun w => normThree p * stripT p B (i q) (j q) (s q) a x none w)
      (lightC p a (i q) (j q) x * centeredAt p (s q) a b x)
  gradient : ∀ a b x, x≤b → b<0 → ∀ e, WickEnd b
    (fun w => damping e (-x) * (-1/(x:ℂ))^4 * normThree p *
      (stripT p B (i q) (j q) (s q) a x (some false) w +
        stripT p B (i q) (j q) (s q) a x (some true) w))
    (commonG p i j s a q e b x)
  mixed : ∀ a b x, x≤b → b<0 → ∀ e : ℝ, WickEnd b
    (fun w => damping e (-x) * normThree p / (x:ℂ)^4 *
      stripU p B (i q) (j q) (s q) a x w)
    (commonU p i j s a q e b x)

include h hp ha
lemma pointC {i j s : ℝ → Vec} (hi : 0<mag (i q)) (hj : 0<mag (j q)) (hs : 0<mag (s q)) :
    WickC p (f 0) i j s q := by
  refine ⟨fun a _ _ hx hb => endPlain h hp ha hi hj hs a hx hb,
    fun a _ _ hx hb e => endGrad h hp ha hi hj hs a hx hb e,?_⟩
  intro a b x hx hb e
  have l := (endU h hp hj hs a hx hb (i:=i q)).scale (damping e (-x) * normThree p / (x:ℂ)^4)
  convert l using 1
  simp only [commonU,finiteBody,normThree,currentBase]
  ring

theorem wickC {i j s : ℝ → Vec} {R : ℝ} (hR : 0<R) (c : ExchangeSqueezed.Moving R i j s) :
    ∀ᶠ q in pos0, WickC p (f 0) i j s q ∧ WickC p (f 0) j i s q := by
  filter_upwards [self_mem_nhdsWithin,c.scale.eventually (lt_mem_nhds hR),
    c.swap.scale.eventually (lt_mem_nhds hR)] with q hq hi hj
  have hs : 0<mag (s q) := by rwa [c.radial q hq]
  exact ⟨pointC h hp ha hi hj hs, pointC h hp ha hj hi hs⟩

end MWZ.CommonBC
