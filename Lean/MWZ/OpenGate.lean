module
public import MWZ.OpenTail
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The two bounded later-time domains. For free moments use the complement of the finite future window. For time ordering use the actual restricted integral. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe

def gate (b c : ℝ) (o : Bool) :=
  if o then Rate.domain b c o else (Rate.domain b c o)ᶜ

def strip (b c : ℝ) (o : Bool) :=
  if o then Rate.low b c o else (Rate.low b c o)ᶜ

lemma gate_ms (b c : ℝ) (o : Bool) : MeasurableSet (gate b c o) := by
  unfold gate; split
  · exact Rate.domain_ms _ _ _
  exact (Rate.domain_ms _ _ _).compl

lemma strip_ms (b c : ℝ) (o : Bool) : MeasurableSet (strip b c o) := by
  unfold strip; split
  · exact Rate.low_ms _ _ _
  exact (Rate.low_ms _ _ _).compl

lemma strip_le {b c z : ℝ} {o : Bool} (hb : -1≤b) (h : z ∈ strip b c o) :
    max z 1 ≤ 1 + if o then |c| else 0 := by
  cases o <;> simp [strip,Rate.low] at h ⊢
  · linarith
  linarith [neg_le_abs c,h.2]

lemma restrict (b c : ℝ) (o d : Bool) (ho : d = true → o = false)
    {t z : ℝ} (ht : z<t) :
    pair d t z ∈ gate b c o ↔ z ∈ strip b c o := by
  unfold gate strip
  split
  · exact Rate.restrict_pair _ _ _ _ ho ht
  exact not_congr (Rate.restrict_pair _ _ _ _ ho ht)

lemma off : ∀ᵐ x ∂Rate.space, x 0 ≠ x 1 := by
  have : NullSingletonClass Tilt.line := by unfold Tilt.line; infer_instance
  have : NullSingletonClass Tilt.allTime := by unfold Tilt.allTime; infer_instance
  have m := measurePreserving_piFinTwo (α := fun _ => ℝ) (fun _ => Tilt.allTime)
  have h : ∀ᵐ x ∂Tilt.allTime.prod Tilt.allTime, x.1 ≠ x.2 := by
    rw [Measure.ae_prod_iff_ae_ae (by measurability)]
    exact .of_forall fun x => by
      rw [ae_iff]
      simp
  exact m.quasiMeasurePreserving.ae h

lemma size {b c : ℝ} {o : Bool} {x : Times 2} (hx : Tilt.neg x)
    (h : x ∈ (Rate.free o)ᶜ) (j : x ∈ gate b c o) (ho : x 0 ≠ x 1) :
    ‖x‖ ≤ 1 + if o then |c| else 0 := by
  cases o
  · exact Rate.size_rest false hx h (b:=0) (c:=c) ⟨(hx 0).le,(hx 1).le,by simp⟩ ho
  exact Rate.size_rest true hx h (b:=b) (c:=c) j ho

lemma paid {d : ℝ} (hd : 0<d) (c : ℝ) (o : Bool) :
    Rate.weight d c o * (1 + if o then |c| else 0) ≤ 1 + 1/d := by
  set x := if o then |c| else 0
  have hx : 0≤x := by unfold x;split <;> simp
  have a := (Rate.weights hd c o).2
  rw [mul_add,mul_one]
  refine add_le_add a ?_
  change Real.exp (-(d*x))*x ≤ _
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),← mul_div_assoc,mul_one,le_div_iff₀ hd]
  linarith [Real.add_one_le_exp (d*x)]
end MWZ.OpenEnd
