module
public import MWZ.BDOrderAMain
public import MWZ.BDOrderBCSoft
public import MWZ.OrdersMixedA

/-! The complex continuation of a hard density is fixed by its values at
negative real times. No regularized integral value enters this definition.
With logarithmic coordinates the lift is entire and unique. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA.Native
open MWZ.LogPlane MWZ.Window MWZ.BDOrderBC MWZ.Spectrum
set_option maxHeartbeats 400000

def extendsTo (W : Wave) (F : Hol) :=
  Differentiable ℂ F ∧ ∀ t : ℝ, t<0 → F (LogPlane.edge t) = W t

open Classical in
def extend (W : Wave) : Hol :=
  if h : ∃ F, extendsTo W F then h.choose else 0

lemma unicity {W : Wave} {F G : Hol} (f : extendsTo W F) (g : extendsTo W G) : F=G := by
  have u : Tendsto (fun x : ℝ => (x:ℂ)) pos0 (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      ((continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))),by
        filter_upwards [self_mem_nhdsWithin] with x hx using ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'⟩
  have e : ∃ᶠ z in 𝓝[≠] (0:ℂ), F z = G z := by
    intro h
    obtain ⟨x,hx⟩ := (u.eventually h).exists
    have a := neg_lt_zero.mpr (Real.exp_pos x)
    have z := (f.2 _ a).trans (g.2 _ a).symm
    simp only [LogPlane.edge,neg_neg,Real.log_exp] at z
    exact hx z
  have j := (f.1.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (g.1.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ _) e
  exact funext fun x => j (mem_univ x)

theorem identify {F : Hol} {W : Wave} (h : Differentiable ℂ F)
    (r : ∀ t : ℝ, t<0 → F (LogPlane.edge t) = W t) : extend W = F := by
  have k : ∃ G, extendsTo W G := ⟨F,h,r⟩
  rw [extend,dite_eq_left k]
  exact unicity k.choose_spec ⟨h,r⟩

lemma lifting {W : Wave} {a : Bool} {z : ℝ} (h : Admits a z W) :
    Lift a z W (extend W) := by
  obtain ⟨F,q⟩ := h
  rw [identify q.grade.diff q.real]
  exact q

def flat (p : Model) (j : Vec) (q a : Bool) (v : ℝ) : Orders.Field := fun θ w =>
  BDOrderBC.contour a (extend (fun t => Moving.phase a * Split.scaled p (mag j) q a v t)) θ w.1 w.2 +
    Orders.adjustedCT p j q a v (-w.2)

def directFn (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : Wave :=
  fun t => (-1/(t:ℂ))^4 * General.directFn p i j q a v t

def direct (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : Orders.Field := fun θ w =>
  BDOrderBC.contour a (extend (directFn p i j q a v)) θ w.1 w.2 +
    General.counter p i j q a v (-w.2)

def lineFn (p : Model) (j : Vec) (q a : Bool) (t : ℝ) :=
  limUnder SoftRetarded.endFilter (fun w => External.lineAt w p j q a t)

def mixedFn (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) (t : ℝ) :=
  (-1/(t:ℂ))^4 * (Split.outside p i a v t * lineFn p j q a t)

def nested (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : Orders.Field := fun θ w =>
  BDOrderBC.contour a (extend (mixedFn p i j q a v)) θ w.1 w.2

def moved (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : Orders.Field := fun θ w =>
  nested p i j q a v θ w - nested p (-j) j q a v θ w

def arm (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : Orders.Field := fun θ w =>
  General.average2 (flat p j q a v θ w) (flat p i q a v θ w) +
    (direct p i j q a v θ w -
      General.average2 (direct p (-j) j q a v θ w) (direct p (-i) i q a v θ w)) +
    moved p i j q a v θ w + moved p j i q a v θ w

def pair (p : Model) (K : Mom) (s : ℝ) : Orders.Field := fun θ w =>
  General.combine p K s (fun q a v => arm p (K 0) (K 1) q a v θ w)
     (fun q a v => arm p (K 2) (K 3) q a v θ w)

end MWZ.BDOrderA.Native
