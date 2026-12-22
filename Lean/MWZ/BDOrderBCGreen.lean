module
public import MWZ.BDOrderBCSharp
/-! With U the left and V the right fundamental mode on a branch,
the three intervals of the ordered convolution are
V f_a on the incoming ray, U f_a on the shared final interval,
and −U f_{!a} on the other complete branch. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.ExchangeCharged MWZ.External SoftRetarded
variable {p : Model} {k t : ℝ} {W : Bool → Wave} {S : Bool → Hol}

def incoming (p : Model) (k : ℝ) (a : Bool) (S : Bool → Hol) :=
  vol (weight (small p a k) (S a))
def outgoing (p : Model) (k : ℝ) (a b : Bool) (S : Bool → Hol) :=
  vol (weight (large p a k) (S b))
def green (p : Model) (k : ℝ) (a : Bool) (S : Bool → Hol) (B : ℂ) (z : ℂ) :=
  large p a k z * tail a (incoming p k a S) z -
    small p a k z * prim (outgoing p k a a S) z +
    small p a k z * (B + bd (!a) (outgoing p k a (!a) S))
def gap (p : Model) (k : ℝ) (a : Bool) (S : Bool → Hol) (b : ℝ) :=
  prim (outgoing p k a a S) (LogPlane.edge b) -
    prim (outgoing p k a (!a) S) (LogPlane.edge b)

def ordered (p : Model) (k : ℝ) (a : Bool) (S : Bool → Hol) (θ T b : ℝ) (z : ℂ) :=
  large p a k z * (prim (incoming p k a S) z -
      prim (incoming p k a S) (pt a (Real.log (-T)) θ)) +
    small p a k z * ((prim (outgoing p k a a S) (LogPlane.edge b) -
      prim (outgoing p k a a S) z) -
      contour (!a) (weight (large p a k) (S (!a))) θ T b)

lemma Lift.ftc {W : Wave} (h : Lift a r W F) {T : ℝ} (hT : T<0) (ht : t<0) :
    (∫ x in T..t, W x) = prim (vol F) (LogPlane.edge t) - prim (vol F) (LogPlane.edge T) := by
  apply real_eq hT ht h.grade.time.diff
  intro x hx
  rw [edge_eta hx,h.real _ hx]

variable (hk : 0<k) (hs : ∀ b, Lift b r (W b) (S b))
include hk hs
lemma order_shape (p : Model) (a : Bool) (θ T b : ℝ) (z : ℂ) :
    ordered p k a S θ T b z = large p a k z *
      (prim (incoming p k a S) z - prim (incoming p k a S) (pt a (Real.log (-T)) θ)) -
      small p a k z * prim (outgoing p k a a S) z +
      small p a k z * (gap p k a S b + prim (outgoing p k a (!a) S)
        (pt (!a) (Real.log (-T)) θ)) := by
  rw [ordered,contour_eq (((other_mode p a hk).density (hs (!a))).grade.time.diff)]
  unfold gap outgoing
  ring

lemma order_edge (p : Model) (a : Bool) {T b : ℝ} (hT : T<0) (hb : b<0) (ht : t<0) :
    ordered p k a S 0 T b (LogPlane.edge t) = leftMode p a k t *
      (∫ x in T..t, density (rightMode p a k) (W a) x) +
      rightMode p a k t * ((∫ x in t..b, density (leftMode p a k) (W a) x) -
        ∫ x in T..b, density (leftMode p a k) (W (!a)) x) := by
  rw [ordered,contour_eq (((other_mode p a hk).density (hs (!a))).grade.time.diff),
    ((small_mode p a hk).density (hs a)).ftc hT ht,
    ((large_mode p a hk).density (hs a)).ftc ht hb,
    ((other_mode p a hk).density (hs (!a))).ftc hT hb,
    (small_mode p a hk).real _ ht,large_real p a hk ht,pt_zero,pt_zero]
  rfl

lemma graded (p : Model) (a : Bool) (hr : r<0) (B : ℂ) :
    Grade a (green p k a S B) (max 0 (k+r)) := by
  have i : Grade a (incoming p k a S) r := by
    simpa only [zero_add] using! ((small_mode p a hk).density (hs a)).grade.time
  have o : Grade a (outgoing p k a a S) (k+r) :=
    ((large_mode p a hk).density (hs a)).grade.time
  have j := (small_mode p a hk).grade.mul o.primitive_bound
  rw [zero_add] at j
  have d := (small_mode p a hk).grade.mul
    (fixed a (B+bd (!a) (outgoing p k a (!a) S)))
  rw [zero_add] at d
  exact ((((large_mode p a hk).grade.mul (i.tail_bound hr)).mono
    (le_max_right _ _)).sub j).add (d.mono (le_max_left _ _))

lemma green_limit (p : Model) (a : Bool) (hr : r<0) {B : ℂ}
    (hb : Tendsto (fun w : Cutoffs => gap p k a S w.b) endFilter (𝓝 B)) :
    ∀ᶠ θ in pos0, ∀ z : ℂ, Tendsto (fun w : Cutoffs => ordered p k a S θ w.a w.b z)
      endFilter (𝓝 (green p k a S B z)) := by
  have v := ((small_mode p a hk).density (hs a)).ray (by linarith)
  have u := ((other_mode p a hk).density (hs (!a))).ray (by linarith)
  have h (U : Hol) (b : Bool) (d : Differentiable ℂ (vol U)) (θ : ℝ)
      (q : Tendsto (fun T => contour b U θ T (-1)) atBot
        (𝓝 (tail b (vol U) (LogPlane.edge (-1))))) :
      Tendsto (fun w : Cutoffs => prim (vol U) (pt b (Real.log (-w.a)) θ)) endFilter
        (𝓝 (bd b (vol U))) := by
    simp_rw [contour_eq d,tail] at q
    have l := (tendsto_const_nhds (x:=prim (vol U) (LogPlane.edge (-1)))).sub q
    simp only [sub_sub_cancel] at l
    exact l.comp (show Tendsto Cutoffs.a endFilter atBot from tendsto_iff_comap.mpr inf_le_left)
  filter_upwards [v,u] with θ hv hu
  intro z
  have d := h _ _ (((small_mode p a hk).density (hs a)).grade.time.diff) _ (hv (-1))
  have j := h _ _ (((other_mode p a hk).density (hs (!a))).grade.time.diff) _ (hu (-1))
  have m := hb
  simp_rw [order_shape hk hs p a]
  exact (((tendsto_const_nhds.sub d).const_mul _).sub_const _).add ((m.add j).const_mul _)

omit hk hs in
lemma soft_other (p : Model) (k : ℝ) (a : Bool) (z : ℂ) :
    large p a k z = if a then small p (!a) k z else -small p (!a) k z := by
  cases a <;> rfl
end MWZ.BDOrderBC
