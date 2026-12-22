module
public import MWZ.WedgeReadFirst
/-! Initial Abel average applied after common future removal and frequency extraction, with no change to the earlier vertex integral. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

variable {K : Mom} (hk : 0<mag (K 2)) (hl : 0<mag (K 3))
  (eq : mag (K 2) = mag (K 3)) (hz : K 2+K 3=0)

lemma sample_mul (f : Cutoffs → ℂ) (x t : ℝ) (z : ℂ) :
    sampleAt (fun w => f w * z) x t = sampleAt f x t * z := by
  unfold sampleAt
  split <;> simp

include hk hl eq hz in
lemma resolve {f : Cutoffs → ℂ} {y : ℂ} (g : Reads f y) :
    Join.Result (fun d w => f w * Switch.arm p (K 2) (K 3) (!q) (!u) d)
      (y * sumAt (index p.m (!u)) (out p (K 3) (!q))) := by
  let R := fun e => ∑ z, Tilt.valued p q u (K 2) (K 3) e z
  have t (e : ℝ) : Switch.arm p (K 2) (K 3) (!q) (!u) e = R e := by simp only [Switch.arm,Bool.not_not,R]
  simp only [t]
  constructor
  · intro d e a he ha ha'
    simp only [sample_mul,← mul_assoc]
    exact (g.1 e a he ha ha').mul_const (R d)
  obtain ⟨L,A,B⟩ := g.2
  refine ⟨fun e => L e * R (min e 1),?_,?_⟩
  · intro e he
    apply ((A e he).mul_const (R (min e 1))).congr
    intro x
    simp only [Join.avg,observation,InIn.average,add_mul,← intervalIntegral.integral_mul_const,
      sample_mul,mul_assoc]
  · apply (B.mul (Past.all_right p hk hl eq hz q u)).congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
    rw [min_eq_left he.2.le]

def answer (K : Mom) (A : Amps) : Amps :=
  fun q u => A q u * sumAt (index p.m (!u)) (out p (K 3) (!q))

def observe (F : ℝ → Cutoffs → ℝ → ℂ) (x : ℝ) : Reg :=
  Join.avg (fun d v => (x:ℂ)^(9/2:ℂ) * Join.rebuild p (before (F d) v.a) x)

include hk hl eq hz in
theorem evaluate (F : ℝ → Cutoffs → ℝ → ℂ) (A : ℝ → Amps) (Z : Amps)
    (c : ∀ q u, Reads (fun w => A w.a q u) (Z q u))
    (g : ∀ e, 0<e → e≤1 → ∀ a, a<0 → ∀ h, 0<h →
       Tendsto (fun b => F e (W a b) h) future (𝓝 (closed p K a e h (A a)))) (x : ℝ) :
    Evaluates (observe p F x) ((x:ℂ)^(9/2:ℂ) * synthesis p (answer p K Z) x) := by
  have s (b z : Bool) := (resolve p b z hk hl eq hz (c b z)).scale (wave p b z x)
  have t : Join.Result (fun d w => synthesis p (coeff p K d (A w.a)) x)
      (synthesis p (answer p K Z) x) := by
    simp only [synthesis,coeff,answer,Fintype.sum_bool]
    exact ((s true true).add (s true false)).add ((s false true).add (s false false))
  obtain ⟨L,M,N⟩ := (t.scale ((x:ℂ)^(9/2:ℂ))).holds
  refine ⟨L,fun e he => ?_,N⟩
  have f (v : Cutoffs) := measured p hk hl (lt_min he one_pos) (min_le_right _ _)
    v.ha x (F (min e 1)) (g _ (lt_min he one_pos) (min_le_right _ _) _ v.ha)
  simpa only [observe,Join.avg,f] using M e he

end MWZ.Wedge
