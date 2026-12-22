module
public import MWZ.CommonBCWickBase
/-! Contractions at a common final time for diagrams (b), (d) and (e). -/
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

open MWZ.Attach (HD HB HE)
def stripD (p : Model) (B : ℂ) (K : Mom) (q : ℝ) (a : Bool) (x : ℝ) (w : Cutoffs) :=
  strip p (ray q) a x (HD p K true ![a] ![x])
    (Attach.rawD p B (Attach.route K q) true ![a] ![x] w)

def stripB (p : Model) (B : ℂ) (K : Mom) (q : ℝ) (a : Bool) (x y : ℝ) (w : Cutoffs) :=
  ∑ d : Bool, Attach.three fun z => strip p (ray q) a x (HB p K true z ![d,a] ![y,x])
    (Attach.rawB p B (Attach.route K q) true z ![d,a] ![y,x] w)

def stripE (p : Model) (B : ℂ) (K : Mom) (q : ℝ) (a : Bool) (x : ℝ) (w : Cutoffs) :=
  ∑ l : Bool, Attach.rawHard w (fun z d y =>
    strip p (ray q) a x (HE p K true l z ![a,d] ![x,y])
      (Attach.rawE p B (Attach.route K q) true l z ![a,d] ![x,y] w)) true

variable (h : EOM p g pot f U) (hp : Physical p P) (ha : p.α≠0)
  (l : OpenLegs K q) (hq : 0<q) (a : Bool) (hx : x≤b) (hb : b<0)
include h hp l hq hx hb

include ha in
lemma endD : WickEnd b (fun w => ((p.Λ:ℂ)^3/p.α) * stripD p (f 0) K q a x w)
    (lightD p a K x * centeredAt p (ray q) a b x) := by
  have d : 0<mag (ray q) := by rwa [radial hq]
  apply ((leaf_end hp d a hx hb).scale _).congr
  intro w
  have eq : Attach.rawD p (f 0) (Attach.route K q) true ![a] ![x] w =
      HD p K true ![a] ![x] * lineAt w p (ray q) false a x :=
    Attach.reduceD h (k:=Attach.route K q) d true _ _ _
  have t : ExchangeDirect.inputs K (mag (K 0)) (mag (K 1)) (mag (K 2)) :=
    ⟨rfl,rfl,rfl,l.l,l.m,l.r⟩
  rw [stripD,eq,strip_eq hp d a (hx.trans_lt hb),← mul_assoc,ExchangeDirect.place_weight ha t a (hx.trans_lt hb)]
  rfl

lemma endB (y : ℝ) : WickEnd b (stripB p (f 0) K q a x y)
    (rawAt p K q none a b x y) := by
  have m : 0<mag (ray q) := by rwa [radial hq]
  have eq (d : Bool) (z : Option Bool) (w : Cutoffs) :
      Attach.rawB p (f 0) (Attach.route K q) true z ![d,a] ![y,x] w =
      HB p K true z ![d,a] ![y,x] * lineAt w p (ray q) false a x :=
    Attach.reduceB h (k:=Attach.route K q) m true (l.d none) z _ _ _
  let J d := Attach.three fun z => HB p K true z ![d,a] ![y,x]
  have r d := (leaf_end hp m a hx hb).scale (J d)
  rw [rawAt,Fintype.sum_bool]
  apply ((r true).add (r false)).congr
  intro w
  simp only [stripB,Fintype.sum_bool,J,Attach.three,eq,strip_eq hp m a (hx.trans_lt hb)]
  ring

lemma endE (e : ℝ) : WickEnd b
    (fun w => damping e (-x) / (x:ℂ)^4 * stripE p (f 0) K q a x w)
    (commonE p K a q e b x) := by
  have m : 0<mag (ray q) := by rwa [radial hq]
  have eq (u d z : Bool) (y : ℝ) (w : Cutoffs) :
      Attach.rawE p (f 0) (Attach.route K q) true u z ![a,d] ![x,y] w =
      HE p K true u z ![a,d] ![x,y] * lineAt w p (ray q) false a x :=
    Attach.reduceE h (k:=Attach.route K q) m true l.r u z _ _ _
  let J u w := Attach.rawHard w (fun z d y =>
    strip p (ray q) a x (HE p K true u z ![a,d] ![x,y])
      (Attach.rawE p (f 0) (Attach.route K q) true u z ![a,d] ![x,y] w)) true
  have r (u : Bool) : WickEnd b (J u)
      (pairBase p K u a x * centeredAt p (ray q) a b x * reversedAt p (K 2) a b x) := by
    apply (((leaf_end hp m a hx hb).scale _).mul (back_end hp l.r a hx hb)).congr
    intro w
    refine Eq.symm (pair_contract p a x (K 2) w _ ?_)
    intro z d y
    rw [eq,strip_eq hp m a (hx.trans_lt hb)]
    simp only [HE,pairBase,Attach.link,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  have v := ((r true).add (r false)).scale (damping e (-x) / (x:ℂ)^4)
  simp only [commonE,finiteBody,stripE,Fintype.sum_bool]
  convert v using 1
  ring
end MWZ.CommonBC
