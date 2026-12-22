module
public import MWZ.BDOrderBCSloped
/-! Full line certificates. The limiting value, the differentiated
Green equation and the finite primitive refer to the same SK sum. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.External SoftRetarded
open MWZ.Switching (eqOp)
open MWZ.BDOrderA (body flux)
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {S : Bool → Hol} {W : Wave}
  {V : Bool → Wave} {A : ℂ} {k q t : ℝ} {i j : Vec}

structure Line (p : Model) (k : ℝ) (a : Bool) (S : Bool → Hol)
    (A : ℂ) (W : Wave) (s : ℝ) : Prop where
  response : Response p k a S A W s
  jet : Jet a s W
  ray : ∀ᶠ θ in pos0, ∀ t<0, Tendsto (fun w => A * insert p k a S θ t w)
    endFilter (𝓝 (extend W (pt a (Real.log (-t)) θ)))
  driven : ∀ z, eqOp (LogPlane.V k p.m) (extend W) z = A * S a z
  contact : ∀ θ T t z, eqOp (LogPlane.V k p.m) (ordered p k a S θ T t) z = S a z
  seam : ∀ w : Cutoffs, w.a<w.b → ∀ θ,
    let Z b := ordered p k b S θ w.a w.b
    Z a (LogPlane.edge w.b) = Z (!a) (LogPlane.edge w.b) ∧
    deriv (Z a) (LogPlane.edge w.b) = deriv (Z (!a)) (LogPlane.edge w.b)

lemma Response.line (hk : 0<k) (hs : ∀ b, Lift b r (V b) (S b)) (hr : r<0)
    (h : Response p k a S A W (max 0 (k+r))) :
    Line p k a S A W (max 0 (k+r)) := by
  have d := fun b => (hs b).grade.diff
  refine ⟨h,h.jet hk hs hr,h.ray hk hs hr,?_,order_driven p hk a d,
    fun _ hw => order_seam p hk a d hw⟩
  intro z
  obtain ⟨B,f,_⟩ := h.solution
  have g := (graded hk hs p a hr B).diff
  have m := linear_op g g A 0 (LogPlane.V k p.m) z
  simp only [zero_mul,add_zero,green_driven p hk a d] at m
  rw [f.extend_eq]
  exact m

def Reduction (p : Model) (a : Bool) (i : Vec) (q k : ℝ) (U W : Wave) :=
  let F := extend U
  let G := extend W
  (∀ w : Cutoffs, w.a<w.b → ∀ θ, Switching.trace (sloped w θ) a (body a i q k p.m F G) =
      BDOrderA.flux a i F G (LogPlane.edge w.b) - BDOrderA.flux a i F G (pt a (Real.log (-w.a)) θ)) ∧
    ∀ᶠ θ in pos0, Tendsto (fun T => BDOrderA.flux a i F G (pt a (Real.log (-T)) θ)) atBot (𝓝 0)

lemma reduce {U : Wave} (hi : 0<mag i) (u : Jet a 0 U)
    (w : Jet a s W) (j : s<mag i) : Reduction p a i q k U W :=
  along_parts hi u.lift.grade w.lift.grade u.slope w.slope j q k p.m

variable (hp : Physical p P) (ha : p.α≠0)
include hp ha

lemma soft_line (hk : 0<k) (a : Bool) :
    Line p k a (soft p k) (pref p) (removed p P a k) 0 := by
  have h : Response p k a (soft p k) (pref p) (removed p P a k) (max 0 (k+-k)) := by
    rw [add_neg_cancel,max_self]
    exact soft_all hp ha hk a
  simpa only [add_neg_cancel,max_self] using
    h.line hk (fun b => soft_lift p b hk) (neg_lt_zero.mpr hk)

lemma hard_layer (hi : 0<mag i) (a : Bool) :
    Jet a 0 (ExchangeBox.rawLimit p i a) ∧
    (∀ᶠ θ in pos0, ∀ t<0,
      Tendsto (fun w => conj (pref p * insert p (mag i) (!a) (soft p (mag i)) θ t w))
        endFilter (𝓝 (extend (ExchangeBox.rawLimit p i a) (pt a (Real.log (-t)) θ)))) ∧
    ∀ t<0, Tendsto (fun w => lineAt w p i true a t) endFilter (𝓝 (ExchangeBox.rawLimit p i a t)) :=
  ⟨hard_jet hp ha hi a,hard_curve hp ha hi a,fun _ ht => (ExchangeBox.line_limit hp hi a ht).1⟩

lemma mixed_reduction (hi : 0<mag i) (hj : 0<mag j) (hq : 0<q) (a : Bool) :
    Reduction p a i q (mag j) (fun t => Triad.centered p a t q) (ExchangeBox.rawLimit p j a) :=
  reduce hi (centered_jet hp ha hq a) (hard_jet hp ha hj a) hi

lemma charged_line (c a : Bool) (hk : 0<k) (ht : 0<t) (hi : 0<mag i)
    (hj : k<t+mag i) :
    let U := ExchangeCharged.source p c k t i
    Line p k a (fun b => extend (U b)) 1 (hard p k a U) (max 0 (k+-t)) := by
  have j := fun b => (forces hp ha c ht hi k b).lift
  obtain ⟨S,l,u⟩ := charged hp ha c a hk ht hi hj
  dsimp only
  apply Response.line hk j (neg_lt_zero.mpr ht)
  simp_rw [(l _).extend_eq]
  exact u

lemma charged_reduction (hq : 0<q) (c a : Bool) (hk : 0<k) (ht : 0<t)
    (hi : 0<mag i) (hj : 0<mag j) (m : k<t+mag i) (n : k<mag j+t) :
    Reduction p a j q k (fun x => Triad.centered p a x q)
      (hard p k a (ExchangeCharged.source p c k t i)) :=
  reduce hj (centered_jet hp ha hq a) (charged_line hp ha c a hk ht hi m).jet
    (max_lt hj (by linarith))

end MWZ.BDOrderBC
