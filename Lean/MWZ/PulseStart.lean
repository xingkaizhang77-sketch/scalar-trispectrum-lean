module
public import MWZ.PulseRead
/-! Both orientations leave precisely the same surface power before
multiplication by the SK sign. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pulse
open Clock.Bulk.SK.Initial MWZ.Original.Bridge.Past MWZ.Moving
variable {k m s : ℝ} {u du v dv : Wave}
set_option maxHeartbeats 2000000
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Fields
variable (p : Model) {i j : Vec} (hj : 0<mag j) {z : ℝ} (hz : z^2=p.m^2)

theorem on_front (hu : Free k (Δ m) u du) (bu : BDData k s u du)
    (hv : Free k (Δ m) v dv) (bv : BDData k (-s) v dv)
    (hk : 0 < k) (hs : s^2=1) (hm : m≠0)
    (wr : ∀ x : ℝ, x < 0 → du x*v x-dv x*u x = s*(x:ℂ)^2) :
    Join.First (fun w => front p false true m k s u v dv w +
      Moving.W p false true * pole (-p.l) k m (-w.a)) 0 := by
  have h := fixed_mixing p false true hu bu hv hk hs hm 0
  have a := (Join.only_past (f:=fun x => pulse m k s u (-x) * pairEdge (-p.l) k v dv x -
    pole (-p.l) k m (-x)) (read_subtracted (-p.l) hu bu hv bv hk hs hm wr)).scale
      (Moving.W p false true)
  have y := h.sub a
  rw [mul_zero,sub_zero] at y
  apply y.change
  intro w _
  simp only [Fields.separate,front,edge_at_zero,Split.freq,Bool.false_eq_true,ite_false]
  ring

def residue (p : Model) (k : ℝ) :=
  (p.Λ:ℂ) * (k:ℂ)^2 * (extNorm k)^2 * Moving.W p false true * (-p.l:ℂ)
def surfacePower (p : Model) (k z t : ℝ) :=
  residue p k * tone (Δ (z + -p.l)-1) 0 t

lemma identify (k z t : ℝ) :
    2*I*p.Λ * (-(k:ℂ)^2 * extNorm k) * (-(Moving.W p false true) *
      pole (-p.l) k z t) = surfacePower p k z t := by
  simp only [pole,surfacePower,residue,ofReal_neg]
  ring_nf
  simp only [I_sq]
  ring

theorem initial_limit (b : Bool) :
    Join.First (fun w => Fields.initial p hj hz b w - surfacePower p (mag j) z (-w.a)) 0 := by
  let V := asVacuum (vacuumAt p hj) hz
  have n := Moving.ne p hz
  have wr (x : ℝ) (hx : x<0) : V.dv x * V.u x - V.du x * V.v x = (-1:ℝ)*(x:ℂ)^2 := by
    rw [← neg_sub, V.wronskian x hx];simp
  let d := 2*I*p.Λ * (-(mag j:ℂ)^2 * extNorm (mag j))
  cases b
  · have g := (on_front p V.free V.posData V.negative V.negData hj (by norm_num)
      n (by simpa using V.wronskian)).scale d
    rw [mul_zero] at g
    apply g.change
    intro w _
    rw [← identify]
    simp only [Fields.initial,remnant,front,Moving.W,V,d,Bool.false_eq_true,ite_true,ite_false]
    ring
  · have g := (on_front p V.negative V.negData V.free (by simpa using V.posData) hj
      (by norm_num) n wr).scale d
    rw [mul_zero] at g
    apply g.change
    intro w _
    rw [← identify]
    simp only [Fields.initial,remnant,front,Moving.W,V,d,ite_true,Bool.false_eq_true,ite_false]
    ring

end MWZ.Pulse
