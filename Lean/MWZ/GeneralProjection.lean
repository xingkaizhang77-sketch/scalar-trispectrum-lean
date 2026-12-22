module
public import MWZ.GeneralEnd
public import MWZ.GeneralPath

/-! Project at the actual, conserved quartet. In particular, do not evaluate
a second or third soft momentum with the original external labels.
The two subtractions of an equal-energy arm are added back with their
own actual normalizations. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window MWZ.Window.Split MWZ.External MWZ.Spectrum MWZ.FiniteCollapsed
open MWZ.Moving (Block)

def counter (p : Model) (i j : Vec) (q a : Bool) (v r : ℝ) : ℂ :=
  front a (mag i) (mag j) * plainCoef p *
    ((r:ℂ)^Clock.s (freq p q+v)/Clock.s (freq p q+v))

def fix (p : Model) (i j : Vec) (q : Bool) (w : Cutoffs) : Block := fun a v =>
  average2 (Local.edge p (-j) j q w a v) (Local.edge p (-i) i q w a v) +
  (counter p i j q a v (-w.b) -
    average2 (counter p (-j) j q a v (-w.b)) (counter p (-i) i q a v (-w.b)))

def directAt (w : Cutoffs) (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) :=
  triplet w p i j q a v + counter p i j q a v (-w.b)

def placed (p : Model) (i j : Vec) (q : Bool) (w : Cutoffs) : Block := fun a v =>
  average2 (Local.fp p (-j) j q w a v) (Local.fp p (-i) i q w a v) +
  (directAt w p i j q a v -
    average2 (directAt w p (-j) j q a v) (directAt w p (-i) i q a v)) +
  changeMix w p i j q a v + changeMix w p j i q a v

variable (w : Cutoffs) (p : Model) (i j : Vec) (q : Bool)

theorem decomposition : placed p i j q w = rawAt w p i j q + fix p i j q w := by
  funext a v
  simp only [placed,fix,Local.fp,Pi.add_apply,directAt,average2]
  rw [(decompose w p q a v i j).1]
  ring

lemma balanced (v : ℝ) : Moving.sumAt v (fix p i j q w) = 0 := by
  have a := Local.edge_sum p (-j) j q w v
  have b := Local.edge_sum p (-i) i q w v
  unfold Moving.sumAt at *
  simp only [fix,average2,counter,front,Moving.phase,MWZ.sign,Bool.false_eq_true,
    ite_true,ite_false]
  rw [add_eq_zero_iff_eq_neg] at a b
  rw [a,b]
  ring

def combine (p : Model) (K : Mom) (s : ℝ) (L R : Bool → Block) :=
  ∑ b : Bool, tensor (weighted s p.m (L b)) (weighted s p.m (R (!b))) (flipAt K)

def cut (w : Cutoffs) (p : Model) (K : Mom) (s : ℝ) :=
  combine p K s (fun b => placed p (K 0) (K 1) b w) (fun b => placed p (K 2) (K 3) b w)

def extra (w : Cutoffs) (p : Model) (K : Mom) :=
  ∑ b : Bool, if flipAt K then
    Local.products p.m (rawAt w p (K 0) (K 1) b) (fix p (K 2) (K 3) (!b) w) true
    else Local.products p.m (fix p (K 0) (K 1) b w) (rawAt w p (K 2) (K 3) (!b)) false

def ordered (w : Cutoffs) (p : Model) (K : Mom) :=
  timeOrder w p K + (if mag (K 0)+mag (K 1)=mag (K 2)+mag (K 3) then tie w p 1 K else 0) -
    extra w p K

variable {d D s : ℝ} {K : Mom} (hd : 0<d) (cfg : GeneralDiff.Config d D K) (hs : 0<s)

lemma expand (s m : ℝ) (L R U V : Block)
    (hU : ∀ v, Moving.sumAt v U = 0) (hV : ∀ v, Moving.sumAt v V = 0) (f : Bool) :
    tensor (weighted s m (L+U)) (weighted s m (R+V)) f =
      tensor (weighted s m L) (weighted s m R) f +
      (if f then Local.products m L V true else Local.products m U R false) := by
  have sums (X Y : Block) (h : ∀ v, Moving.sumAt v Y = 0) (v : ℝ) :
      Moving.sumAt v (X+Y) = Moving.sumAt v X := by
    have b := h v
    simp only [Moving.sumAt,Pi.add_apply] at *
    linear_combination b
  rw [Local.labels,Local.labels]
  simp only [Moving.joinedAt,sums L U hU,sums R V hV,add_assoc]
  cases f
  · rw [Local.sum_right _ _ _ _ hV,ite_eq_right (by decide)]
    apply congrArg (_ + ·)
    simp only [Local.products,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [tensor,Moving.column,Pi.add_apply,ite_false,Bool.false_eq_true,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  · rw [Local.sum_left _ _ _ _ hU,ite_eq_left rfl]
    apply congrArg (_ + ·)
    simp only [Local.products,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [tensor,Moving.column,Pi.add_apply,ite_true,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring

include hd cfg hs in
lemma cut_eq : cut w p K s = sew (stub w p s) K (flipAt K) + extra w p K := by
  have h := cfg.legal hd
  rw [cut,combine,sew,extra,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [decomposition,decomposition,actual w p (h 0 (by decide)) (h 1 (by decide)) b hs,
    actual w p (h 2 (by decide)) (h 3 (by decide)) (!b) hs]
  exact expand _ _ _ _ _ _ (balanced w p _ _ _) (balanced w p _ _ _) _

open Clock.BD.Schlafli
include hd cfg hs in
theorem split : Sample.channel p K (BD.Schlafli.mode s p.m) 0 0 collapsed w =
    Sample.error p K s 0 0 w + cut w p K s + ordered w p K := by
  have h := cfg.legal hd
  rw [Sample.error,Sample.same p w K (approxMode s p.m),
    Switch.channel w p 0 hs hd cfg.1 cfg.2.1,Switch.release w p hs hd cfg.1 cfg.2.1,
    Probe.separated w p hs hd cfg.1 cfg.2.1,collect_all,Local.equal_correction w p hs h,
    cut_eq w p hd cfg hs,ordered]
  abel
end MWZ.General
