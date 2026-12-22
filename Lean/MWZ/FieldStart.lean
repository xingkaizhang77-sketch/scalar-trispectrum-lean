module
public import MWZ.FieldPulse
import all Clock.ContactSurface
/-! Resolve the initial mixed leg into its absolutely convergent source
and the explicit derivative-source bracket. Keep the bracket visible. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Fields
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model)
set_option maxHeartbeats 2000000

open MWZ.Original.Bridge.Past Clock.Bulk.SK Clock.Bulk.SK.Initial
variable {r m s : ℝ} {u du h dh : Wave}

lemma pulse_C (l : ℝ) (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hh : Free r (Δ m) h dh) (bg : BDData r (-s) h dh)
    (hr : 0 < r) (hs : s^2=1) (hm : m ≠ 0) :
    Join.First (fun w => pulse m r s u (-w.a) * Initial.C l r h w.a w.b) 0 := by
  let f := fun (t _ : ℝ) => Initial.C l r h (-t) 0
  have a := C_fast (a := r) l hh bg hm
  have g : Modulation f := by
    have b := C_regular l hh bg hm
    have c := time_rate l hh bg hm le_rfl
    refine ⟨fun _ _ => b.continuousOn,⟨Initial.mass l r h,?_,?_⟩,fun _ _ => tendsto_const_nhds,b,?_⟩
    · exact show 0 ≤ Initial.mass l r h from integral_nonneg fun _ => norm_nonneg _
    · exact fun t _ ht _ => Initial.bound l hh bg hm (neg_lt_zero.mpr ht) le_rfl
    · apply c.trans
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),abs_of_pos (by positivity)]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by nlinarith)
  refine Join.make (f := fun x => pulse m r s u (-x) * Initial.C l r h x 0) ?_ ?_
  · intro x hx
    apply ((Initial.future_limit l hh bg hm hx).const_mul _).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Join.closing,dite_eq_left (show x<0 ∧ t<0 from ⟨hx,ht⟩),restrictTo]
  apply reads_window (read_packet g hu bd a hr hs hm)
  intro w _
  simp only [packet,f,neg_neg]

def front (p : Model) (q y : Bool) (m r s : ℝ) (u h dh : Wave) (w : Cutoffs) :=
  pulse m r s u (-w.a) * (Moving.W p q y *
    (pairEdge (Split.freq p q) r h dh w.b - pairEdge (Split.freq p q) r h dh w.a))

lemma subtract (q y : Bool) (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hh : Free r (Δ m) h dh) (bg : BDData r (-s) h dh)
    (hr : 0 < r) (hs : s^2=1) (hm : m ≠ 0) :
    Join.First (fun w => pulse m r s u (-w.a) * Moving.coeff p r q y m h dh (-w.a) w.b -
      front p q y m r s u h dh w) 0 := by
  have z := (pulse_C (Split.freq p q) hu bd hh bg hr hs hm).scale (Moving.D p q y m)
  rw [mul_zero] at z
  apply z.change
  intro w _
  simp only [Moving.coeff,front,neg_neg]
  ring
end MWZ.Fields
