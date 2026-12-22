module
public import MWZ.QuarticSum
public import MWZ.AttachFlip
/-! Keep the Wick sum over the two mixing monomials and the two branches. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}

open Clock.Bulk.SoftRetarded MWZ.FiniteCollapsed
variable {g : Action.Grad} {pot f u : Wave} (h : EOM p g pot f u)
    (hp : External.Physical p P) {i j : Vec} {r s : ℝ}

def route (i j : Vec) : Mom := fun n =>
  if n=0 then i else if n=1 then -i else if n=2 then -j else j

lemma conserved (i j : Vec) :
    route i j 0 + route i j 1 + route i j 2 + route i j 3 = 0 := by simp [route]

def leg (p : Model) (z : ℂ) (i j : Vec) (q a : Bool) (t : ℝ) (w : Cutoffs) :=
  ((mag i:ℂ)^6 * (mag j:ℂ)^6) * Bulk.power (-4) t *
    Attach.rawD p z (route i j) q ![a] ![t] w

def side (p : Model) (a : Bool) (r s t : ℝ) :=
  (weight p a t / 2) * (G p a s t * L a s t * (L a r t * L a r t))

lemma hd_eq (p : Model) (a : Bool) (hi : mag i=r) (hj : mag j=s)
    (hr : 0<r) (hs : 0<s) (ht : t<0) :
    Attach.HD p (route i j) true ![a] ![t] =
    (C p a / 2) * Bulk.power (ix p.l) t *
    (Dyson.leg r a).f t * (Dyson.leg r a).f t * (Dyson.leg s a).f t := by
  have ni : mag (-i) = r := by simpa [mag,scalar] using hi
  have nj : mag (-j) = s := by simpa [mag,scalar] using hj
  simp [Attach.HD,route,ins,Window.factor,Window.charge,Link.phase_eq _ _ ht,
    Attach.light _ (hi.trans_gt hr),Attach.light _ (ni.trans_gt hr),
    Attach.light _ (nj.trans_gt hs),hi,ni,nj,C,Moving.phase]
  ring_nf
  simp

include hp in
lemma line (a : Bool) (hj : mag j=s) (hs : 0<s) (ht : t<0) :
    Tendsto (fun w => (s:ℂ)^3 * External.lineAt w p j false a t) endFilter (𝓝 (G p a s t)) := by
  have := SoftRetarded.path_limit.neBot
  have e := Triad.radial hs
  have y := (hp.actual _ (e.trans_gt hs) a t ht).limUnder_eq
  have z := hp.actual _ (hj.trans_gt hs) a t ht
  rw [hj] at z
  rw [e] at y
  rw [G,Triad.physical,y]
  exact z.const_mul _

include h hp in
theorem leg_limit (a : Bool) (hi : mag i=r) (hj : mag j=s)
    (hr : 0<r) (hs : 0<s) (ht : t<0) :
    Tendsto (leg p (f 0) i j true a t) endFilter (𝓝 (side p a r s t)) := by
  have m : 0<mag (route i j 3) := by simpa [route,hj] using hs
  have z := (line hp a hj hs ht).const_mul
    (Bulk.power (-4) t * ((mag i:ℂ)^6 * (s:ℂ)^3 * Attach.HD p (route i j) true ![a] ![t]))
  have y : Bulk.power (-4) t * ((mag i:ℂ)^6 * (s:ℂ)^3 * Attach.HD p (route i j) true ![a] ![t]) *
      G p a s t = side p a r s t := by
    rw [hd_eq p a hi hj hr hs ht,hi]
    unfold side weight L
    ring
  rw [y] at z
  refine z.congr' (.of_forall fun w => ?_)
  rw [leg,Attach.reduceD h m]
  simp only [show route i j 3 = j by simp [route],Bool.not_true,Matrix.cons_val_zero,hj]
  ring
end MWZ.Quartic
