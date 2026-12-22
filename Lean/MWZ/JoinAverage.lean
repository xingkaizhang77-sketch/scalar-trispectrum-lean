module
public import MWZ.JoinReadout
/-! The limits act on the reconstructed waveform itself.
Probe time, physical ratio and past average are independent variables. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Join
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

open MWZ.Window.Late
variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

def avg (F : ℝ → Cutoffs → ℂ) : Reg :=
  fun e => observation (F (min e 1)) e

structure Result (F : ℝ → Cutoffs → ℂ) (z : ℂ) : Prop where
  regular : ∀ e, Regular (F e)
  holds : Evaluates (avg F) z

variable {F G : ℝ → Cutoffs → ℂ} {b c : ℂ}

lemma Result.add (hf : Result F b) (hg : Result G c) :
    Result (fun t W => F t W + G t W) (b+c) := by
  have v (e x t : ℝ) : sampleAt (fun W => F e W + G e W) x t =
      sampleAt (F e) x t + sampleAt (G e) x t := by unfold sampleAt;split <;> simp
  constructor
  · intro d e x he hx hy
    simp only [v,mul_add]
    exact (hf.regular d e x he hx hy).add (hg.regular d e x he hx hy)
  obtain ⟨L,A,B⟩ := hf.holds
  obtain ⟨M,C,D⟩ := hg.holds
  refine ⟨_,fun e he => ((A e he).add (C e he)).congr' ?_,B.add D⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
  simp only [avg,observation,InIn.average,v,mul_add]
  rw [intervalIntegral.integral_add (hf.regular _ e x he hx.1 hx.2) (hg.regular _ e x he hx.1 hx.2)]
  ring

lemma Result.scale (hf : Result F b) (d : ℂ) :
    Result (fun e W => d*F e W) (d*b) := by
  have v (e x t : ℝ) : sampleAt (fun W => d*F e W) x t = d*sampleAt (F e) x t := by
    unfold sampleAt;split <;> simp
  constructor
  · intro r e x he hx hy
    simp only [v,mul_left_comm (Clock.InIn.weightAt e _) d]
    exact (hf.regular r e x he hx hy).const_mul d
  apply (hf.holds.scale d).congr
  intro e x _ _
  simp only [avg,observation,InIn.average,v,mul_left_comm (Clock.InIn.weightAt e _) d,
    intervalIntegral.integral_const_mul]
  ring

include H in
lemma single (hl : 0<p.l) :
    let K := sortedMom (X 0)
    Result (fun d W => coeff W p q u K d) (answer p q u K) := by
  intro K
  refine ⟨?_,evaluate p q u H hl⟩
  intro f e x he hx hy
  let R := right (frame (-1) x) p q u f (K 2) (K 3)
  let Z := fun W : Cutoffs => earlier p q u (K 0) (K 1) W.a
  have v (t : ℝ) : sampleAt (fun W => coeff W p q u K f) x t = sampleAt Z x t * R := by
    by_cases g : 0<x ∧ 0<t
    · simp only [sampleAt,dite_eq_left g,coeff,Z,R]
      congr 1
      apply same_end
      rw [frame,dite_eq_left (show (-1:ℝ)<0 ∧ 0<x from ⟨by norm_num,hx⟩)]
      rfl
    · simp [sampleAt,g]
  simp only [v,← mul_assoc]
  exact ((weighted p q u (Trace.pos H 1) (Trace.aligned H).1.1 (Surface.early H)
    hl).earlier.1 e x he hx hy).mul_const R

def read (K : Mom) (h : ℝ) :=
  avg (fun d W => (h:ℂ)^(9/2:ℂ) * rebuild p (integral W p K d) h)

include H in
theorem waveform (hl : 0<p.l) (h : ℝ) :
    let K := sortedMom (X 0)
    Evaluates (read p K h) ((h:ℂ)^(9/2:ℂ) * sum p K h) := by
  intro K
  have g (b z : Bool) := (single p b z H hl).scale (Spectrum.wave p b z h)
  have t : Result (fun d W => profile W p K d h) (sum p K h) := by
    simp only [profile,sum,Fintype.sum_bool]
    exact ((g true true).add (g true false)).add ((g false true).add (g false false))
  obtain ⟨L,A,B⟩ := (t.scale ((h:ℂ)^(9/2:ℂ))).holds
  refine ⟨L,fun e he => ?_,B⟩
  have a : (fun W => rebuild p (integral W p K (min e 1)) h) =
      (fun W => profile W p K (min e 1) h) :=
    funext fun W => restore_profile W p H hl (lt_min he one_pos) h
  simpa only [read,avg,funext_iff.mp a] using A e he
end MWZ.Join
