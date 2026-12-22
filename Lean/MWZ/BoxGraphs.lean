module
public import MWZ.BoxMoving
/-! Integrate all remaining times before the soft measurement.
The C graph is tested both with all paths and with the first path alone. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Boxes
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Attach Clock.Bulk.SoftRetarded

def dTerm (p : Model) (B : ℂ) (K : Mom) (a : Signs 1) :=
  peeled p (fun t k => rawD p B (Attach.route K k) true a t)
    (fun t _ => HD p K true a t * initial p (a 0) (t 0))
def bTerm (p : Model) (B : ℂ) (K : Mom) (z : Option Bool) (a : Signs 2) :=
  peeled p (fun t k => rawB p B (Attach.route K k) true z a t)
    (fun t _ => HB p K true z a t * initial p (a 1) (t 1))
def eTerm (p : Model) (B : ℂ) (K : Mom) (s d : Bool) (a : Signs 2) :=
  peeled p (fun t k => rawE p B (Attach.route K k) true s d a t)
    (fun t _ => HE p K true s d a t * initial p (a 0) (t 0))
def cPath (p : Model) (B : ℂ) (K : Mom) (d : Bool) (a : Signs 3) :=
  peeled p (fun t k => rawOne p B (Attach.route K k) d a t)
    (fun t _ => leftC p K true d a t * initial p (a 1) (t 1))
def cTerm (p : Model) (B : ℂ) (K : Mom) (d : Bool) (a : Signs 3) :=
  peeled p (fun t k => rawC p B (Attach.route K k) true d a t) (fun t => background p K d a t)

variable {w : Cutoffs} {p : Model} {K : Mom} {g : Action.Grad} {pot f u : Wave} {P : Bool → Wave} {v : ℝ}
    (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2)
include h hp ha hv

theorem direct (K : Mom) (a : Signs 1) : Commutes w v (dTerm p (f 0) K a) := by
  refine transfer (peel hp ha (a 0) 0 (dHard a) ?_)
    (fun t ht => ⟨_,readD h hp ha hv K a t (negative ht 0)⟩)
  intro t k hk y
  exact reduceD h (k := Attach.route K k) (by change 0<mag (ray k);rwa [radial hk]) true a t y

theorem charged (hk : 0<mag (K 0+K 1)) (z : Option Bool) (a : Signs 2) :
    Commutes w v (bTerm p (f 0) K z a) := by
  refine transfer (peel hp ha (a 1) 1 (bHard hk z a) ?_)
    (fun t ht => ⟨_,readB h hp ha hv hk z a t (negative ht 1)⟩)
  intro t k hl y
  exact reduceB h (k := Attach.route K k) (by change 0<mag (ray k);rwa [radial hl]) true hk z a t y

theorem neutral (hk : 0<mag (K 2)) (s d : Bool) (a : Signs 2) :
    Commutes w v (eTerm p (f 0) K s d a) := by
  refine transfer (peel hp ha (a 0) 0 (eHard hk s d a) ?_)
    (fun t ht => ⟨_,readE h hp ha hv hk s d a t (negative ht 0)⟩)
  intro t k hl y
  exact reduceE h (k := Attach.route K k) (by change 0<mag (ray k);rwa [radial hl]) true hk s d a t y

theorem first (hk : 0<mag (K 0+K 1)) (hj : 0<mag (K 1)) (d : Bool) (a : Signs 3) :
    Commutes w v (cPath p (f 0) K d a) := by
  have eq (t : Times 3) (k : ℝ) (hl : 0<k) (y : Cutoffs) :=
    Attach.single h (K := Attach.route K k) hk hj (by change 0<mag (ray k);rwa [radial hl]) d a t y
  refine transfer (peel hp ha (a 1) 1 (left hk hj d a) eq) ?_
  intro t ht
  exact ⟨_,simple hp ha hv (negative ht 1) (a 1) (leftC p K true d a t) (eq t)⟩

set_option maxHeartbeats 600000 in
theorem two (hk : 0<mag (K 0+K 1)) (hj : 0<mag (K 1)) (hi : 0<mag (K 0)) (d : Bool)
    (a : Signs 3) : Commutes w v (cTerm p (f 0) K d a) := by
  refine transfer ?_ (fun t ht => ⟨_,readC h hp ha hv hk hj hi d a t (negative ht)⟩)
  have := path_limit.neBot
  have A := (fixed (left (p := p) (w := w) hk hj d a)).mul (soft hp ha (a 1) 1)
  have B := (right (p := p) (w := w) hj hi d a).mul (soft hp ha (a 0) 0)
  apply (A.add B).congr
  filter_upwards [self_mem_nhdsWithin,(shifted (K 0)).eventually (lt_mem_nhds hi)] with k h₁ h₂
  intro t ht
  have e := ((ends hp (negative ht 1) (mem_Ioi.mp h₁) (a 1)).const_mul (leftC p K true d a t)).add
    ((ends hp (negative ht 0) (mem_Ioi.mp h₁) (a 0)).const_mul (rightC p (Attach.route K k) true d a t))
  have z : Tendsto (rawC p (f 0) (Attach.route K k) true d a t) endFilter _ :=
    e.congr fun y => (reduceC h (k := Attach.route K k)
      (by change 0<mag (ray k);rwa [radial (mem_Ioi.mp h₁)]) true d hk hj h₂ a t y).symm
  rw [cTerm,peeled,Attach.extract,z.limUnder_eq]
  simp only [centered,physical,Attach.initial,Attach.background,
    show endline p (a 1) (t 1) k = (fun u => lineAt u p (ray k) false (a 1) (t 1)) from rfl,
    show endline p (a 0) (t 0) k = (fun u => lineAt u p (ray k) false (a 0) (t 0)) from rfl]
  ring
end MWZ.Boxes
