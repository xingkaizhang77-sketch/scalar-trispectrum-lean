module
public import MWZ.OpenPast
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Undo the linear factor in the Abel weight at a fixed final surface. This step does not require a sign sum. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open Clock.Bulk.SK
variable (v : ℝ) (a : Bool) (W : Cutoffs) (hb : -1 ≤ W.b)
  (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q : Bool) (hz : k+l=0)

lemma simple_one (e : ℝ) (t : Times 1) :
    simple e ‖t‖ = Tilt.switch e t := by
  have i : ![t 0] = t := by ext j;fin_cases j;rfl
  have j : ‖t‖ = |t 0| := by simpa only [i] using lift1 (t 0)
  simp [simple,Tilt.switch,Tilt.length,j,neg_mul]

def pole (G : Weight 1) (e : ℝ) :=
  ∫ t, one e G v a t ∂Window.base (Span.past W.b) 1

variable {G : Weight 1} (g : ∀ X, Order.acceptable X G) (u : ∀ a, Uniform (G a))
include g u in
lemma derive (t : ℝ) (ht : 0<t) :
    HasDerivAt (fun t : ℝ => (t:ℂ) * pole v a W G t⁻¹)
      (Spectrum.full (raw G 0 v ![a]) t⁻¹ (-W.b)) t := by
  let μ := Window.base (Span.past W.b) 1
  let f := raw G 0 v ![a]
  have i (e : ℝ) (he : 0<e) : Integrable (fun y => simple e ‖y‖ * f y) μ := by
    simp only [simple_one,f,raw,← mul_assoc]
    exact Rate.outer_int g u 0 v ![a] W.hb he
  have m : AEStronglyMeasurable f μ := by
    have h : Continuous (fun y : Times 1 => (simple 1 ‖y‖)⁻¹) := by
      apply Continuous.inv₀
      · unfold simple; fun_prop
      exact fun _ => Complex.exp_ne_zero _
    apply (h.aestronglyMeasurable.mul (i 1 one_pos).aestronglyMeasurable).congr
    exact .of_forall fun x => inv_mul_cancel_left₀ (Complex.exp_ne_zero _) _
  have h := (Past.differentiable m i t ht).2
  simp only [Past.laplace,simple_one,f,raw,← mul_assoc] at h
  simp only [pole,one,Spectrum.full,Spectrum.weighted,Tilt.tilt,raw,neg_neg,← mul_assoc]
  exact h

include g u in
lemma pole_past {e : ℝ} (he : 0<e) :
    Tendsto (fun x => Rate.moment (Sector.clip W x) e true G 0 a v) atBot
      (𝓝 (pole v a W G e)) := by
  have h (X : Cutoffs) : Rate.moment X e true G 0 a v = Split.moment X (Tilt.tilt e G) 0 v ![a] := by
    have i (f : Signs 1 → ℂ) : (∑ b, f b) = ∑ b : Bool, f ![b] := by
      rw [Window.Late.splitSigns]; simp only [Window.Late.emptySigns]; rfl
    rw [Rate.moment,i,←Rate.one]
    cases a <;> simp <;> rfl
  simp only [h]
  exact exhaust W (Rate.outer_int g u 0 v ![a] W.hb he)

include hl eq hb hz in
theorem direct_open (hv : v ≠ 0) :
    Tendsto (fun d : ℝ × ℝ => ∑ z : Option Bool,
      Rate.moment (Sector.clip W d.2) d.1 true (Split.direct p k l q z) 0 a v)
      scan (𝓝 (contactAt v a p q W.b k l)) := by
  let V := fun z => Split.direct p k l q z
  have g (z : Option Bool) := fun X => direct_reg X p k l q z
  have u (z : Option Bool) := direct_growth p hl (eq.symm ▸ hl) q z
  have h : Tendsto (fun e => ∑ z : Option Bool, pole v a W (V z) e)
      pos0 (𝓝 (contactAt v a p q W.b k l)) := by
    apply unweight _ (open_trio v a W hb p hl eq q hz hv)
    intro t ht
    simp only [trio,Finset.mul_sum]
    exact HasDerivAt.fun_sum fun z _ => derive v a W (g z) (u z) t ht
  apply cascade h
  filter_upwards [self_mem_nhdsWithin] with e he
  exact tendsto_finsetSum _ fun z _ => pole_past v a W (g z) (u z) he
end MWZ.OpenEnd
