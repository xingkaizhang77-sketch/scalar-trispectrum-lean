module
public import MWZ.EndTotal
/-! The subtraction on the raw current is exactly the power left by
the endpoint Wronskian, for each sign separately. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Surface
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model) {i j : Vec} (hj : 0 < mag j) (q b : Bool) {v a t : ℝ}

lemma identify (hv : v^2 = p.m^2) (w : Cutoffs) :
    Branch.surface p i j q b v w = Flux.fromEnd p i j q w b v := by
  simp only [Branch.surface,Branch.subterm,Flux.fromEnd,Pi.sub_apply,Flux.leading,
    Flux.lead,Trace.amount_eq p (mag j) q _ hv,Split.endpoint,ct,pinch,Flux.oscill]
  ring

lemma timed {F : Cutoffs → ℂ} {x z : ℂ} {W : Wave}
    (r : Reads F x) (k : Tendsto W future (𝓝 z)) :
    Reads (fun w => W w.b * F w) (z*x) := by
  have v (u y : ℝ) : sampleAt (fun w => W w.b * F w) u y = W (-u) * sampleAt F u y := by
    unfold sampleAt;split <;> simp
  constructor
  · intro e u he hu hs
    simp only [v,mul_left_comm (weightAt e _) (W _)]
    exact (r.1 e u he hu hs).const_mul _
  obtain ⟨A,hA,tA⟩ := r.2
  refine ⟨fun e => z * A e,fun e he => ?_,tA.const_mul z⟩
  have h : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) future := by
    simpa using (tendsto_neg_nhdsGT (a := (0:ℝ)))
  apply ((k.comp h).mul (hA e he)).congr
  intro u
  simp only [Function.comp_apply,observation,InIn.average,v,
    mul_left_comm (weightAt e _) (W _),intervalIntegral.integral_const_mul]
  ring

lemma stable (c : ℂ) : Mean.Safe (fun _ => c) :=
  Mean.stable continuousOn_const (Asymptotics.IsBigO.of_bound ‖c‖ (by simp))

lemma closed (W : Wave) (z : ℂ) (k : Tendsto W future (𝓝 z)) :
    Reads (fun w => W w.b) z := by
  simpa using timed ((stable 1).read tendsto_const_nhds) k
end MWZ.Surface
