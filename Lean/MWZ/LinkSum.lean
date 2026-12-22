module
public import MWZ.LinkPlan
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Late
def Tracks (w : Cutoffs) (C z : ℂ) (u : V) := Has w z (fun t => C * tr u t)
lemma Tracks.plus {w : Cutoffs} {C x y : ℂ} {u v : V}
    (a : Tracks w C x u) (b : Tracks w C y v) : Tracks w C (x+y) (u+v) := by
  unfold Tracks at *
  refine (a.add b).congr ?_
  intro t _
  rw [addTr,mul_add]
variable {M : Model} {g : Action.Grad} {pot f v₀ : Wave}
    (h : EOM M g pot f v₀) (w : Cutoffs) (X : Late.Legs)
include h
set_option maxHeartbeats 3800000

lemma runA : Tracks w (overall M X.p X.q X.r X.s)
    (foldA (startA w M (f 0)) X.p X.q X.r X.s)
    (foldA (outA w M (physical M X w.ha)) X.p X.q X.r X.s) := by
  have hp : 0 < mag (X.p) := X.nonzero _ (by simp)
  have hq : 0 < mag (X.q) := X.nonzero _ (by simp)
  have hr : 0 < mag (X.r) := X.nonzero _ (by simp)
  have hs : 0 < mag (X.s) := X.nonzero _ (by simp)
  have hpq : 0 < mag (X.p+X.q) := X.nonzero _ (by simp)
  have hpr : 0 < mag (X.p+X.r) := X.nonzero _ (by simp)
  have hps : 0 < mag (X.p+X.s) := X.nonzero _ (by simp)
  have a0 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startA w M (f 0) z X.p X.q X.r X.s)
      (outA w M (physical M X w.ha) z X.p X.q X.r X.s) := by
    exact classA h w X z X.p X.q X.r X.s hp hq hr hs hpq
  have a1 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startA w M (f 0) z X.p X.r X.q X.s)
      (outA w M (physical M X w.ha) z X.p X.r X.q X.s) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.p X.r X.q X.s by unfold overall; ac_rfl]
    exact classA h w X z X.p X.r X.q X.s hp hr hq hs hpr
  have a2 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startA w M (f 0) z X.p X.s X.q X.r)
      (outA w M (physical M X w.ha) z X.p X.s X.q X.r) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.p X.s X.q X.r by unfold overall; ac_rfl]
    exact classA h w X z X.p X.s X.q X.r hp hs hq hr hps
  exact (((Tracks.plus (a0 true) (a0 false)).plus (Tracks.plus (a1 true) (a1 false))).plus (Tracks.plus (a2 true) (a2 false)))

lemma runB : Tracks w (overall M X.p X.q X.r X.s)
    (foldB (startB w M (f 0)) X.p X.q X.r X.s)
    (foldB (outB w M (physical M X w.ha)) X.p X.q X.r X.s) := by
  have hp : 0 < mag (X.p) := X.nonzero _ (by simp)
  have hq : 0 < mag (X.q) := X.nonzero _ (by simp)
  have hr : 0 < mag (X.r) := X.nonzero _ (by simp)
  have hs : 0 < mag (X.s) := X.nonzero _ (by simp)
  have hpq : 0 < mag (X.p+X.q) := X.nonzero _ (by simp)
  have hpr : 0 < mag (X.p+X.r) := X.nonzero _ (by simp)
  have hps : 0 < mag (X.p+X.s) := X.nonzero _ (by simp)
  have hqr : 0 < mag (X.q+X.r) := X.nonzero _ (by simp)
  have hqs : 0 < mag (X.q+X.s) := X.nonzero _ (by simp)
  have hrs : 0 < mag (X.r+X.s) := X.nonzero _ (by simp)
  have a0 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startB w M (f 0) z X.p X.q X.r X.s)
      (outB w M (physical M X w.ha) z X.p X.q X.r X.s) := by
    exact classB h w X z X.p X.q X.r X.s hp hq hr hs hpq
  have a1 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startB w M (f 0) z X.p X.q X.s X.r)
      (outB w M (physical M X w.ha) z X.p X.q X.s X.r) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.p X.q X.s X.r by unfold overall; ac_rfl]
    exact classB h w X z X.p X.q X.s X.r hp hq hs hr hpq
  have a2 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startB w M (f 0) z X.p X.r X.q X.s)
      (outB w M (physical M X w.ha) z X.p X.r X.q X.s) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.p X.r X.q X.s by unfold overall; ac_rfl]
    exact classB h w X z X.p X.r X.q X.s hp hr hq hs hpr
  have a3 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startB w M (f 0) z X.p X.r X.s X.q)
      (outB w M (physical M X w.ha) z X.p X.r X.s X.q) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.p X.r X.s X.q by unfold overall; ac_rfl]
    exact classB h w X z X.p X.r X.s X.q hp hr hs hq hpr
  have a4 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startB w M (f 0) z X.p X.s X.q X.r)
      (outB w M (physical M X w.ha) z X.p X.s X.q X.r) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.p X.s X.q X.r by unfold overall; ac_rfl]
    exact classB h w X z X.p X.s X.q X.r hp hs hq hr hps
  have a5 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startB w M (f 0) z X.p X.s X.r X.q)
      (outB w M (physical M X w.ha) z X.p X.s X.r X.q) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.p X.s X.r X.q by unfold overall; ac_rfl]
    exact classB h w X z X.p X.s X.r X.q hp hs hr hq hps
  have a6 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startB w M (f 0) z X.q X.r X.p X.s)
      (outB w M (physical M X w.ha) z X.q X.r X.p X.s) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.q X.r X.p X.s by unfold overall; ac_rfl]
    exact classB h w X z X.q X.r X.p X.s hq hr hp hs hqr
  have a7 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startB w M (f 0) z X.q X.r X.s X.p)
      (outB w M (physical M X w.ha) z X.q X.r X.s X.p) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.q X.r X.s X.p by unfold overall; ac_rfl]
    exact classB h w X z X.q X.r X.s X.p hq hr hs hp hqr
  have a8 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startB w M (f 0) z X.q X.s X.p X.r)
      (outB w M (physical M X w.ha) z X.q X.s X.p X.r) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.q X.s X.p X.r by unfold overall; ac_rfl]
    exact classB h w X z X.q X.s X.p X.r hq hs hp hr hqs
  have a9 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startB w M (f 0) z X.q X.s X.r X.p)
      (outB w M (physical M X w.ha) z X.q X.s X.r X.p) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.q X.s X.r X.p by unfold overall; ac_rfl]
    exact classB h w X z X.q X.s X.r X.p hq hs hr hp hqs
  have a10 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startB w M (f 0) z X.r X.s X.p X.q)
      (outB w M (physical M X w.ha) z X.r X.s X.p X.q) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.r X.s X.p X.q by unfold overall; ac_rfl]
    exact classB h w X z X.r X.s X.p X.q hr hs hp hq hrs
  have a11 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startB w M (f 0) z X.r X.s X.q X.p)
      (outB w M (physical M X w.ha) z X.r X.s X.q X.p) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.r X.s X.q X.p by unfold overall; ac_rfl]
    exact classB h w X z X.r X.s X.q X.p hr hs hq hp hrs
  exact ((((((((((((Tracks.plus (a0 true) (a0 false)).plus (Tracks.plus (a1 true) (a1 false))).plus (Tracks.plus (a2 true) (a2 false))).plus (Tracks.plus (a3 true) (a3 false))).plus (Tracks.plus (a4 true) (a4 false))).plus (Tracks.plus (a5 true) (a5 false))).plus (Tracks.plus (a6 true) (a6 false))).plus (Tracks.plus (a7 true) (a7 false))).plus (Tracks.plus (a8 true) (a8 false))).plus (Tracks.plus (a9 true) (a9 false))).plus (Tracks.plus (a10 true) (a10 false))).plus (Tracks.plus (a11 true) (a11 false)))

lemma runC : Tracks w (overall M X.p X.q X.r X.s)
    (foldC (startC w M (f 0)) X.p X.q X.r X.s)
    (foldC (outC w M (physical M X w.ha)) X.p X.q X.r X.s) := by
  have hp : 0 < mag (X.p) := X.nonzero _ (by simp)
  have hq : 0 < mag (X.q) := X.nonzero _ (by simp)
  have hr : 0 < mag (X.r) := X.nonzero _ (by simp)
  have hs : 0 < mag (X.s) := X.nonzero _ (by simp)
  have hpq : 0 < mag (X.p+X.q) := X.nonzero _ (by simp)
  have hpr : 0 < mag (X.p+X.r) := X.nonzero _ (by simp)
  have hps : 0 < mag (X.p+X.s) := X.nonzero _ (by simp)
  have hqr : 0 < mag (X.q+X.r) := X.nonzero _ (by simp)
  have hqs : 0 < mag (X.q+X.s) := X.nonzero _ (by simp)
  have a0 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startC w M (f 0) z X.p X.q X.r X.s)
      (outC w M (physical M X w.ha) z X.p X.q X.r X.s) := by
    exact classC h w X z X.p X.q X.r X.s hp hq hr hs hpq
  have a1 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startC w M (f 0) z X.p X.q X.s X.r)
      (outC w M (physical M X w.ha) z X.p X.q X.s X.r) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.p X.q X.s X.r by unfold overall; ac_rfl]
    exact classC h w X z X.p X.q X.s X.r hp hq hs hr hpq
  have a2 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startC w M (f 0) z X.p X.r X.q X.s)
      (outC w M (physical M X w.ha) z X.p X.r X.q X.s) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.p X.r X.q X.s by unfold overall; ac_rfl]
    exact classC h w X z X.p X.r X.q X.s hp hr hq hs hpr
  have a3 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startC w M (f 0) z X.p X.r X.s X.q)
      (outC w M (physical M X w.ha) z X.p X.r X.s X.q) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.p X.r X.s X.q by unfold overall; ac_rfl]
    exact classC h w X z X.p X.r X.s X.q hp hr hs hq hpr
  have a4 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startC w M (f 0) z X.p X.s X.q X.r)
      (outC w M (physical M X w.ha) z X.p X.s X.q X.r) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.p X.s X.q X.r by unfold overall; ac_rfl]
    exact classC h w X z X.p X.s X.q X.r hp hs hq hr hps
  have a5 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startC w M (f 0) z X.p X.s X.r X.q)
      (outC w M (physical M X w.ha) z X.p X.s X.r X.q) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.p X.s X.r X.q by unfold overall; ac_rfl]
    exact classC h w X z X.p X.s X.r X.q hp hs hr hq hps
  have a6 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startC w M (f 0) z X.q X.p X.r X.s)
      (outC w M (physical M X w.ha) z X.q X.p X.r X.s) := by
    have hqp : 0 < mag (X.q+X.p) := by rw [add_comm]; exact hpq
    rw [show overall M X.p X.q X.r X.s = overall M X.q X.p X.r X.s by unfold overall; ac_rfl]
    exact classC h w X z X.q X.p X.r X.s hq hp hr hs hqp
  have a7 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startC w M (f 0) z X.q X.p X.s X.r)
      (outC w M (physical M X w.ha) z X.q X.p X.s X.r) := by
    have hqp : 0 < mag (X.q+X.p) := by rw [add_comm]; exact hpq
    rw [show overall M X.p X.q X.r X.s = overall M X.q X.p X.s X.r by unfold overall; ac_rfl]
    exact classC h w X z X.q X.p X.s X.r hq hp hs hr hqp
  have a8 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startC w M (f 0) z X.q X.r X.s X.p)
      (outC w M (physical M X w.ha) z X.q X.r X.s X.p) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.q X.r X.s X.p by unfold overall; ac_rfl]
    exact classC h w X z X.q X.r X.s X.p hq hr hs hp hqr
  have a9 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startC w M (f 0) z X.q X.s X.r X.p)
      (outC w M (physical M X w.ha) z X.q X.s X.r X.p) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.q X.s X.r X.p by unfold overall; ac_rfl]
    exact classC h w X z X.q X.s X.r X.p hq hs hr hp hqs
  have a10 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startC w M (f 0) z X.r X.p X.s X.q)
      (outC w M (physical M X w.ha) z X.r X.p X.s X.q) := by
    have hrp : 0 < mag (X.r+X.p) := by rw [add_comm]; exact hpr
    rw [show overall M X.p X.q X.r X.s = overall M X.r X.p X.s X.q by unfold overall; ac_rfl]
    exact classC h w X z X.r X.p X.s X.q hr hp hs hq hrp
  have a11 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startC w M (f 0) z X.r X.q X.s X.p)
      (outC w M (physical M X w.ha) z X.r X.q X.s X.p) := by
    have hrq : 0 < mag (X.r+X.q) := by rw [add_comm]; exact hqr
    rw [show overall M X.p X.q X.r X.s = overall M X.r X.q X.s X.p by unfold overall; ac_rfl]
    exact classC h w X z X.r X.q X.s X.p hr hq hs hp hrq
  exact ((((((((((((Tracks.plus (a0 true) (a0 false)).plus (Tracks.plus (a1 true) (a1 false))).plus (Tracks.plus (a2 true) (a2 false))).plus (Tracks.plus (a3 true) (a3 false))).plus (Tracks.plus (a4 true) (a4 false))).plus (Tracks.plus (a5 true) (a5 false))).plus (Tracks.plus (a6 true) (a6 false))).plus (Tracks.plus (a7 true) (a7 false))).plus (Tracks.plus (a8 true) (a8 false))).plus (Tracks.plus (a9 true) (a9 false))).plus (Tracks.plus (a10 true) (a10 false))).plus (Tracks.plus (a11 true) (a11 false)))

lemma runD : Tracks w (overall M X.p X.q X.r X.s)
    (foldD (startD w M (f 0)) X.p X.q X.r X.s)
    (foldD (outD w M (physical M X w.ha)) X.p X.q X.r X.s) := by
  have hp : 0 < mag (X.p) := X.nonzero _ (by simp)
  have hq : 0 < mag (X.q) := X.nonzero _ (by simp)
  have hr : 0 < mag (X.r) := X.nonzero _ (by simp)
  have hs : 0 < mag (X.s) := X.nonzero _ (by simp)
  have a0 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startD w M (f 0) z X.p X.q X.r X.s)
      (outD w M (physical M X w.ha) z X.p X.q X.r X.s) := by
    exact classD h w X z X.p X.q X.r X.s hp hq hr hs
  have a1 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startD w M (f 0) z X.p X.q X.s X.r)
      (outD w M (physical M X w.ha) z X.p X.q X.s X.r) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.p X.q X.s X.r by unfold overall; ac_rfl]
    exact classD h w X z X.p X.q X.s X.r hp hq hs hr
  have a2 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startD w M (f 0) z X.p X.r X.s X.q)
      (outD w M (physical M X w.ha) z X.p X.r X.s X.q) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.p X.r X.s X.q by unfold overall; ac_rfl]
    exact classD h w X z X.p X.r X.s X.q hp hr hs hq
  have a3 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startD w M (f 0) z X.q X.r X.s X.p)
      (outD w M (physical M X w.ha) z X.q X.r X.s X.p) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.q X.r X.s X.p by unfold overall; ac_rfl]
    exact classD h w X z X.q X.r X.s X.p hq hr hs hp
  exact ((((Tracks.plus (a0 true) (a0 false)).plus (Tracks.plus (a1 true) (a1 false))).plus (Tracks.plus (a2 true) (a2 false))).plus (Tracks.plus (a3 true) (a3 false)))

lemma runE : Tracks w (overall M X.p X.q X.r X.s)
    (foldE (startE w M (f 0)) X.p X.q X.r X.s)
    (foldE (outE w M (physical M X w.ha)) X.p X.q X.r X.s) := by
  have hp : 0 < mag (X.p) := X.nonzero _ (by simp)
  have hq : 0 < mag (X.q) := X.nonzero _ (by simp)
  have hr : 0 < mag (X.r) := X.nonzero _ (by simp)
  have hs : 0 < mag (X.s) := X.nonzero _ (by simp)
  have a0 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startE w M (f 0) z X.p X.q X.r X.s)
      (outE w M (physical M X w.ha) z X.p X.q X.r X.s) := by
    exact classE h w X z X.p X.q X.r X.s hp hq hr hs
  have a1 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startE w M (f 0) z X.p X.r X.q X.s)
      (outE w M (physical M X w.ha) z X.p X.r X.q X.s) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.p X.r X.q X.s by unfold overall; ac_rfl]
    exact classE h w X z X.p X.r X.q X.s hp hr hq hs
  have a2 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startE w M (f 0) z X.p X.s X.q X.r)
      (outE w M (physical M X w.ha) z X.p X.s X.q X.r) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.p X.s X.q X.r by unfold overall; ac_rfl]
    exact classE h w X z X.p X.s X.q X.r hp hs hq hr
  have a3 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startE w M (f 0) z X.q X.r X.p X.s)
      (outE w M (physical M X w.ha) z X.q X.r X.p X.s) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.q X.r X.p X.s by unfold overall; ac_rfl]
    exact classE h w X z X.q X.r X.p X.s hq hr hp hs
  have a4 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startE w M (f 0) z X.q X.s X.p X.r)
      (outE w M (physical M X w.ha) z X.q X.s X.p X.r) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.q X.s X.p X.r by unfold overall; ac_rfl]
    exact classE h w X z X.q X.s X.p X.r hq hs hp hr
  have a5 (z : Bool) : Tracks w (overall M X.p X.q X.r X.s)
      (startE w M (f 0) z X.r X.s X.p X.q)
      (outE w M (physical M X w.ha) z X.r X.s X.p X.q) := by
    rw [show overall M X.p X.q X.r X.s = overall M X.r X.s X.p X.q by unfold overall; ac_rfl]
    exact classE h w X z X.r X.s X.p X.q hr hs hp hq
  exact ((((((Tracks.plus (a0 true) (a0 false)).plus (Tracks.plus (a1 true) (a1 false))).plus (Tracks.plus (a2 true) (a2 false))).plus (Tracks.plus (a3 true) (a3 false))).plus (Tracks.plus (a4 true) (a4 false))).plus (Tracks.plus (a5 true) (a5 false)))

theorem tracked : Tracks w (overall M X.p X.q X.r X.s)
    (mixed w M (f 0) X.p X.q X.r X.s)
    (mixedV w M (physical M X w.ha) X.p X.q X.r X.s) := by
  exact ((((runA h w X).plus (runB h w X)).plus (runC h w X)).plus (runD h w X)).plus (runE h w X)
end MWZ.Link
