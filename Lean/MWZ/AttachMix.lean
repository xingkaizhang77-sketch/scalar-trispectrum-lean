module
public import MWZ.AttachB
/-! Evaluate a second mixing from its actual temporal and ordinary vertices.
The bare part on the outer window is kept throughout. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window MWZ.External Clock.Bulk.SoftRetarded
variable {p : Model} {i : Vec} {r v x : ℝ} {c : Cutoffs} {a : Bool}
  (hv : v^2=p.m^2) (hi : mag i = r) (V : Vacuum r v) (eq : V.u = BD.Schlafli.mode r v)
  (ha : p.α ≠ 0)

def both (z : Bool) (f : Bool → ℂ) := if z then f false + f true else f false
def weight (p : Model) (i : Vec) (l b : Bool) (y : ℝ) :=
  ins p (.mixing true l) b y * Window.external i l b y / pref p

def field (p : Model) (r : ℝ) (z b : Bool) : Wave :=
  let w := (SoftRetarded.path 0).window p.l p.m
  if z then Bulk.full w (Dyson.leg r b) (d p) p.l (bg p)
  else Bulk.charge w (Dyson.leg r b)

lemma field_reg (p : Model) (r : ℝ) (z b : Bool) : Bulk.Reg (field p r z b) := by
  cases z
  · exact ccharge _ _
  · exact cfull _ _ _ _ _

include ha hi in
lemma mixing (hr : 0<r) (z b : Bool) {y : ℝ} (hy : y<0) :
    both z (fun l => weight p i l b y) = MWZ.sign b * (I*field p r z b y) := by
  have g : 0<mag i := by rw [hi];exact hr
  have n := ofReal_ne_zero.mpr ha
  have m := ofReal_ne_zero.mpr p.scale_pos.ne'
  cases z <;> simp [both,weight,ins,Window.factor,Window.charge,pref,field,Bulk.full,
    Bulk.charge,Bulk.neutral,vel,light i g,slope i g b hy,hi,d,bg,Cutoffs.window,Link.phase_eq _ _ hy]
  all_goals field_simp

def hard (p : Model) (V : Vacuum r v) (c : Cutoffs) (z a : Bool) (x : ℝ) :=
  if z then
    if a then (PairFlux.rawForward p.l V (d p) (bg p) c).f x
    else (PairFlux.rawReturn p.l V (d p) (bg p) c).f x
  else
    if a then (SK.plus p.l r r V.kernel c).G.f x
    else (SK.minus p.l r r V.kernel c).G.f x

lemma field_eq (p : Model) (hx : x ∈ Icc c.a c.b) (z a : Bool) :
    kernel V c (field p r z) a x = hard p V c z a x := by
  have h : OuterCut.clip c.a c.b x = x :=
    (congrArg (max c.a) (min_eq_left hx.2)).trans (max_eq_right hx.1)
  unfold kernel
  cases a <;> cases z <;> simp only [OuterCut.ordered,h,ite_true,Bool.false_eq_true,ite_false] <;> rfl

def rawHard (w : Cutoffs) (W : Bool → Bool → Wave) (z : Bool) :=
  integrate w (fun b y => both z fun l => W l b y)

variable {W : Bool → Bool → Wave} {A : ℂ}
    (hw : ∀ l b y, y<0 → W l b y = A * (weight p i l b y * link p i a b x y))

include ha hv hi eq hw
theorem finite_mix (hx : x ∈ Icc c.a c.b) (z : Bool) :
    rawHard c W z = A * hard p V c z a x := by
  rw [← field_eq V p hx]
  apply collapse hv (hx.1.trans hx.2) hi V eq (field_reg p r z) a x A
  intro b y hy
  rw [← mixing hi ha V.pos z b hy]
  cases z <;> simp only [both,Bool.false_eq_true,ite_false,ite_true,hw _ b y hy]; ring
end MWZ.Attach
