module
public import MWZ.CommonSourceDefs
public import MWZ.LocalColumn
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.FiniteCollapsed
open MWZ.Window.Split

theorem paired_amp (k m : ℝ) (a u : Bool) :
    amp k m a u * amp k m (!a) (!u) =
    (normSq (BD.late (index m (if a then u else !u))) : ℂ) := by
  rw [Local.opposite m k a u]
  cases a <;> cases u <;> simp [amp,term,Modes.osc,ix,mul_comm,← mul_conj]

lemma z_re (p : Model) (u : Bool) : (z p u).re = 3 / 2 := by
  simp [z,Δ,ix]

lemma z_ne (p : Model) (u : Bool) : z p u ≠ 0 := by
  intro h
  have e := z_re p u
  rw [h] at e
  norm_num at e
end MWZ.CommonBC
