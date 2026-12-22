module
public import MWZ.FieldInsertion
import all Clock.InitialAlgebra
/-! Comparison with separate initial times. The mixing bracket is held
at a fixed lower endpoint in the iterated test only. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Fields
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)
set_option maxHeartbeats 2000000

open MWZ.Original.Bridge.Past Clock.Bulk.SK Clock.Bulk.SK.Initial
variable {r m s : ℝ} {u du : Wave}

lemma isolated (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hr : 0<r) (hs : s^2=1) (hm : m≠0) :
    Join.First (fun w => pulse m r s u (-w.a)) 0 := by
  let f := fun (_ _ : ℝ) => (1:ℂ)
  have h : Modulation f := by
    refine ⟨fun _ _ => continuousOn_const,⟨1,zero_le_one,fun _ _ _ _ => by simp [f]⟩,
      fun _ _ => tendsto_const_nhds,contDiffOn_const,?_⟩
    apply Asymptotics.IsBigO.of_bound 0
    filter_upwards with t
    simp [f]
  have a : FastFamily r r (fun _ t => f t 0) :=
    FastFamily.const (fun _ => 1) continuous_const
  have d := read_packet h hu bd a hr hs hm
  apply Join.only_past (f := fun x => pulse m r s u (-x))
  exact reads_window d (fun w _ => by simp [packet,f])

def separate (q y : Bool) (m r s : ℝ) (u h dh : Wave) (t : ℝ) (w : Cutoffs) :=
  pulse m r s u (-w.a) * (Moving.W p q y *
    (pairEdge (Split.freq p q) r h dh w.b - pairEdge (Split.freq p q) r h dh t))

lemma diagonal (q y : Bool) (m r s : ℝ) (u h dh : Wave) (w : Cutoffs) :
    separate p q y m r s u h dh w.a w = front p q y m r s u h dh w := rfl

theorem fixed_mixing (q y : Bool) (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    {h dh : Wave} (hh : Free r (Δ m) h dh)
    (hr : 0<r) (hs : s^2=1) (hm : m≠0) (t : ℝ) :
    Join.First (separate p q y m r s u h dh t) 0 := by
  let k := Split.freq p q
  let C := Moving.W p q y * (0 - pairEdge k r h dh t)
  have a := (isolated hu bd hr hs hm).scale C
  rw [mul_zero] at a
  have d : Join.First (fun w => separate p q y m r s u h dh t w -
      C * pulse m r s u (-w.a)) 0 := by
    apply Join.vanish
    intro x hx
    have g := (((end_edge k hh hm).sub_const (pairEdge k r h dh t)).const_mul
      (Moving.W p q y)).const_mul (pulse m r s u (-x))
    have e := g.sub_const (C * pulse m r s u (-x))
    rw [mul_comm (pulse m r s u (-x)) C,sub_self] at e
    apply e.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [Join.closing,dite_eq_left (show x<0 ∧ z<0 from ⟨hx,hz⟩),separate,k,restrictTo]
  have c := d.add a
  rw [add_zero] at c
  exact c.change fun w _ => (sub_add_cancel _ _).symm

theorem matched (K : Mom) (u : Bool) :
    let k := mag (K 1)
    let v := index p.m u
    let B := sumAt (index p.m (!u)) (Common.arm p (K 3) true)
    Join.packet p u (converted p (K 1)) * B =
      Cross.amplitudes p K false u +
        2 * Arm.homogeneous p k false (-v) * (factor p (extNorm k) * B) := by
  dsimp only
  rw [two_choices,local_coeff]

end MWZ.Fields
