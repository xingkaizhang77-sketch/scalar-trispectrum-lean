module
public import MWZ.AttachContact
/-! Reverse the charge and all uncontracted contour labels.
The two contractions of class (c) are preserved separately. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window MWZ.External
variable {p : Model} {K : Mom} {g : Action.Grad} {pot f u : Wave}
    (h : EOM p g pot f u) (hs : 0<mag (K 3)) (q : Bool)

lemma contact_flip (p : Model) (b q : Bool) (x : ℝ) :
    conj (ins p (.contact q) b x) = ins p (.contact (!q)) (!b) x := by
  cases b <;> simp [ins,factor,MWZ.sign,charge_flip]

lemma neutral_flip (p : Model) (b d : Bool) (i j : Vec) (x : ℝ) :
    conj (ins p (.neutral d i j) b x) = ins p (.neutral d i j) (!b) x := by
  cases d <;> cases b <;> simp [ins,factor,fac,MWZ.sign]

include h hs
lemma reverseD (a : Signs 1) (t : Times 1) (w : Cutoffs) :
    conj (rawD p (f 0) K q a t w) = rawD p (f 0) K (!q) (flip a) t w := by
  rw [reduceD h hs,reduceD h hs]
  simp only [HD,map_mul,map_ofNat,contact_flip,ext_flip,line_flip]
  rfl

lemma reverseB (hk : 0<mag (K 0+K 1)) (z : Option Bool) (a : Signs 2) (t : Times 2) (w : Cutoffs) :
    conj (rawB p (f 0) K q z a t w) = rawB p (f 0) K (!q) z (flip a) t w := by
  rw [reduceB h hs q hk,reduceB h hs (!q) hk]
  simp only [HB,map_mul,direct_flip,current_flip,ext_flip,prop_flip,line_flip]
  rfl

lemma reverseE (hk : 0<mag (K 2)) (s d : Bool) (a : Signs 2) (t : Times 2) (w : Cutoffs) :
    conj (rawE p (f 0) K q s d a t w) = rawE p (f 0) K (!q) s d (flip a) t w := by
  rw [reduceE h hs q hk,reduceE h hs (!q) hk]
  simp only [HE,map_mul,map_ofNat,neutral_flip,mix_flip,ext_flip,prop_flip,line_flip]
  rfl

lemma reverseC (hk : 0<mag (K 0 + K 1)) (hj : 0<mag (K 1)) (hu : 0<mag (K 0+K 3))
    (d : Bool) (a : Signs 3) (t : Times 3) (w : Cutoffs) :
    conj (rawC p (f 0) K q d a t w) = rawC p (f 0) K (!q) d (flip a) t w := by
  rw [reduceC h hs q d hk hj hu, reduceC h hs (!q) d hk hj hu]
  simp only [leftC,rightC,HC,map_add,map_mul,current_flip,mix_flip,ext_flip,prop_flip,line_flip]
  rfl
end MWZ.Attach
