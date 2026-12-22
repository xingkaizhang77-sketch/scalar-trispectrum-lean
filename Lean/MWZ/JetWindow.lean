module
public import MWZ.JetMoment
/-! Split off one reference initial time. The residual mixed products
each have a zero late-time factor and an integrable past moment. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Surface
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model) {i j : Vec} (hj : 0 < mag j) (q b : Bool) {v a t : ℝ}

def reference (i j : Vec) (q b : Bool) (v : ℝ) : Wave := fun t =>
  if h : t < 0 then Flux.fromEnd p i j q (restrictTo (-1) t (by norm_num) h) b v else 0

lemma varying (eq : mag i = mag j) (v : ℝ) (w : Cutoffs) :
    Flux.fromEnd p i j q w b v - reference p i j q b v w.b =
      C p b v * (left p hj v w.b * one p hj q w.a - right p hj v w.b * other p hj q w.a) := by
  rw [show Flux.fromEnd p i j q w b v =
    Flux.fromEnd p i j q (restrictTo w.a w.b w.ha w.hb) b v from rfl,reference,
    dite_eq_left w.hb,Flux.closed p hj q b w.ha eq,Flux.closed p hj q b _ eq]
  have h := delta p hj q true w.ha v w.hb
  have k := delta p hj q false w.ha v w.hb
  dsimp only at h k
  simp only [pinch,C,left,right,one,other,moment]
  linear_combination (Moving.phase b * multiplier p / (2*Δ v)*2) * (h + k)

lemma fixed (v a : ℝ) :
    Flux.atStart p hj q a b v - Flux.atStart p hj q (-1) b v =
      C p b v * (L (mag j) v * one p hj q a - R (mag j) v * other p hj q a) := by
  simp only [Flux.atStart,Flux.spread,Flux.value,Flux.finite,pinch,C,L,R,one,other,
    moment,change,Flux.coeffAt]
  ring

lemma separate (eq : mag i = mag j) (hv : v^2=p.m^2) (w : Cutoffs) :
    Branch.surface p i j q b v w =
      Flux.atStart p hj q w.a b v + (reference p i j q b v w.b - Flux.atStart p hj q (-1) b v) +
      C p b v * ((left p hj v w.b - L (mag j) v) * one p hj q w.a -
       (right p hj v w.b - R (mag j) v) * other p hj q w.a) := by
  rw [identify p q b hv]
  linear_combination varying p hj q b eq v w - fixed p hj q b v w.a

include hj in
theorem read (eq : mag i = mag j) (hl : 0<p.l) (u : Bool) :
    Reads (Branch.surface p i j q b (index p.m u))
      (Flux.residue p (mag j) q b (index p.m u)) := by
  let v := index p.m u
  have hv := Flux.index_sq u p
  have a := Mean.from_past p hj q hl b u
  have k : Tendsto (reference p i j q b v) future (𝓝 (Flux.atStart p hj q (-1) b v)) :=
    Flux.late p hj q b eq (by norm_num) hv
  have g := closed _ _ (k.sub_const (Flux.atStart p hj q (-1) b v))
  rw [sub_self] at g
  have z := (a.add g).add (error_zero p hj q b hv)
  rw [add_zero,add_zero] at z
  convert z using 1
  funext w
  exact separate p hj q b eq hv w
end MWZ.Surface
