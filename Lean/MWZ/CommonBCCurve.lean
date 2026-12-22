module
public import MWZ.CommonRay
public import MWZ.CommonBCTransport
/-! The charged outer integral, with the upper endpoint kept finite
on every line, has a single analytic continuation for each SK branch. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonRay
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.BDOrderBC MWZ.LogPlane
open MWZ.CommonTransport (Kernel)
variable {U V : Kernel} {F G : Hol} {W : Wave} {r : ℝ}
open MWZ.CommonBC
variable {m : ℝ} {j : Vec} {K : Mom} {q : ℝ}


lemma soft_body (h : Admits a r W) (n : r<0)
    (hp : Physical p P) (ha : p.α≠0) (hj : 0<mag j) :
    Has a (fun e b x => outer W e x * centeredAt p j a b x) := by
  have y : Admits a 0 (rightMode p a (mag j)) := ⟨_,small_mode p a hj⟩
  have m := Has.atom ((h.div_time 2).rmul (centered hp ha hj a)) n
  have u := Has.atom ((h.div_time 2).rmul y) n
  apply (m.sub (u.scale (fun b => CommonBC.tail p (mag j) a b / softScale p (mag j)))).congr
  intro e _ b hb x hx
  rw [centered_eq hp ha hj a hx hb,CommonBC.correction,miss,CommonBC.outer]
  ring

lemma single_body {Y : Bool → Wave} (v : Solved p k a Y) (hk : 0<k)
    (h : Admits a r W) (l : Admits a m (hard p k a Y)) (n : r+m<0) (d : r<0)
    (hp : Physical p P) (ha : p.α≠0) (hj : 0<mag j) :
    Has a (fun e b x => outer (fun t => W t * limited p k a b Y t) e x * centeredAt p j a b x) := by
  have q : Admits a 0 (rightMode p a k) := ⟨_,small_mode p a hk⟩
  have u := soft_body (h.rmul q) d hp ha hj
  apply ((soft_body (h.mul l) n hp ha hj).sub
    (u.scale (ExchangeCharged.span (leftMode p a k) (Y a) (Y (!a))))).congr
  intro e _ b hb x hx
  simp only [CommonBC.outer,limited,(v.reading hx hb).limUnder_eq]
  ring

lemma current_body (hp : Physical p P) (ha : p.α≠0) (hk : 0<k) (ht : 0<t) (hi : 0<mag i)
    (hs : k<t+mag i) (h : Admits a r W) (d : r<0) (n : r+max 0 (k+-t)<0)
    (hj : 0<mag j) (c : Bool) :
    Has a (fun e b x => outer (fun t' => W t' * limited p k a b (sourceAt p c k t i b) t') e x *
      centeredAt p j a b x) := by
  have l := prepare hp ha hk ht hi hs a
  have u c := single_body (l.main c) hk h (charged_line hp ha c a hk ht hi hs).response.admits
    n d hp ha hj
  cases c
  · exact u false
  have z d' := single_body (l.side d') hk h (extraAdmits hp ha hk ht hi hs a d') n d hp ha hj
  apply (((u true).sub ((z true).scale (loss p i true))).sub
    ((z false).scale (loss p i false))).congr
  intro _ _ b hb x hx
  simp only [CommonBC.outer]
  rw [show limited p k a b (sourceAt p true k t i b) x = _ from
    (l.eval hp hi true hx hb).limit.limUnder_eq]
  simp only [CommonBC.value,↓reduceIte]
  ring

theorem current (hp : Physical p P) (ha : p.α≠0) (l : OpenLegs K q) (hq : 0<q)
    (o : Option Bool) (a : Bool) :
    Has a (commonCurrent p K q o a) := by
  have m := prepare hp ha (l.d o) (l.tpos o) l.m (l.ineq o) a
  have t := (exponential a (l.rpos o)).scale (amplitude p o.isSome a (currentR K o))
  have d : 0<mag (Triad.ray q) := by rwa [Triad.radial hq]
  have s : max 0 (ExchangeCharged.diagonal K q o + -currentT K o) < currentR K o :=
    max_lt (l.rpos o) (by linarith [l.out o])
  apply (current_body hp ha (l.d o) (l.tpos o) l.m (l.ineq o) t (neg_lt_zero.mpr (l.rpos o))
    (by linarith) d o.isSome).congr
  intro e _ b hb x hx
  rw [commonCurrent,(read_at hp ha l m e hx hb).2.limUnder_eq]
  rfl

end MWZ.CommonRay
