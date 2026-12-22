module
public import MWZ.RawTags
/-! Leading hard-hierarchy behavior of the actual remaining term.
Both contributions here use the same final time and damping. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Common
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Tilt
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j)
    (q : Bool) {n : ℕ} {e h : ℝ}

open MWZ.Probe
variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

def addition (K : Mom) (e h : ℝ) :=
  ∑ q : Bool, ∑ z : Tag, contribution w p q (K 0) (K 1) e (K 2) (K 3) z h

def rest (K : Mom) (e h : ℝ) :=
  Tilt.integralSum p K w e h + addition w p K e h

include H in
theorem replace (he : 0<e) :
    let K := sortedMom (X 0)
    Tendsto (fun h => addition w p K e h / (h:ℂ)^(9/2:ℂ) -
      Tilt.profile p K (Trace.pos H 1) w e h) pos0 (𝓝 0) := by
  intro K
  have v := tendsto_finsetSum Finset.univ (fun q _ => tendsto_finsetSum Finset.univ
    (fun z _ => one_tag w p (Trace.pos H 1) q (Trace.pos H 2)
      (Trace.pos H 3) he (Trace.aligned H).1.1 z))
  simp only [Finset.sum_const_zero,Finset.sum_sub_distrib,← Finset.sum_div] at v
  apply v.congr
  intro h
  apply congrArg₂ (· - ·) rfl
  unfold Tilt.profile Tilt.strength
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,K]

include H in
theorem cancellation (he : 0<e) :
    let K := sortedMom (X 0)
    Tendsto (fun h => (rest w p K e h - (h:ℂ)^3 * Tilt.leading p K w e) /
      (h:ℂ)^(9/2:ℂ)) pos0 (𝓝 0) := by
  intro K
  have t := (Tilt.expansion p H w he).add (replace w p H he)
  rw [add_zero] at t
  apply t.congr
  intro h
  simp only [K,rest,sub_div,add_div]
  abel

def sample (K : Mom) (x : Past.Arg) :=
  let w := frame x.2.1.1 x.2.1.2
  let h := x.2.2
  (rest w p K x.1 h - (h:ℂ)^3 * Tilt.leading p K w x.1) / (h:ℂ)^(9/2:ℂ)

include H in
theorem removal : Tendsto (sample p (sortedMom (X 0))) Past.Flow (𝓝 0) := by
  intro S hS
  rw [mem_map,mem_curry_iff]
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [eventually_curry_iff]
  exact .of_forall fun t => cancellation (frame t.1 t.2) p H (mem_Ioi.mp he) hS
end MWZ.Common
