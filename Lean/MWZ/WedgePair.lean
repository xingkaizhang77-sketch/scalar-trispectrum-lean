module
public import MWZ.WedgeMoment
/-! Both signed hard-vertex integrals, for general earlier SK weights. Keep all four phases complex. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

abbrev Input := Bool → Bool → Cutoffs → ℂ
abbrev Amps := Bool → Bool → ℂ

def regular (L : Input) (a : ℝ) (A : Amps) :=
  ∀ q u, Tendsto (fun b => L q u (W a b)) future (𝓝 (A q u))

def pair (K : Mom) (e h : ℝ) (L : Input) :=
  if hh : 0<h then
    ∑ q : Bool, ∑ u : Bool, L q u (phys w hh) *
      Switch.fold (phys w hh) p (e/h) (Mean.up h (K 2)) (Mean.up h (K 3)) (!q) (!u)
  else 0

def synthesis (A : Amps) (h : ℝ) :=
  ∑ q, ∑ u, wave p q u h * A q u

def coeff (K : Mom) (e : ℝ) (A : Amps) : Amps :=
  fun q u => A q u * Switch.arm p (K 2) (K 3) (!q) (!u) e

def closed (K : Mom) (a e h : ℝ) (A : Amps) :=
  (h:ℂ)^(9/2:ℂ) * synthesis p (fun q u =>
    A q u * cutArm p (a/h) (K 2) (K 3) (!q) (!u) e) h

def term (K : Mom) (e h : ℝ) (L : Input) :=
  if hh : 0<h then L q u (phys w hh) *
    Switch.fold (back w h) p e (K 2) (K 3) (!q) (!u) else 0

variable {K : Mom} (hk : 0<mag (K 2)) (hl : 0<mag (K 3)) (he : 0<e) (he' : e≤1)
    {L : Input} {a : ℝ} (ha : a<0) {A : Amps} (g : regular L a A)
include hk hl he in
lemma divide (hh : 0<h) (hw : w.a ≤ h*w.b) :
    pair w p K e h L = (h:ℂ)^(9/2:ℂ) * synthesis p
      (fun q u => term w p q u K e h L) h := by
  simp only [pair,synthesis,term,dite_eq_left hh,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  have z := (div_eq_iff (Join.nz p b c hh)).mp (scale w p b c hk hl he hh hw)
  rw [z,Join.normPhase]
  ring

include ha hk hl he he' g in
lemma limit :
    Tendsto (fun x : ℝ × ℝ => term (W a x.2) p q u K e x.1 L) joint
      (𝓝 (coeff p K e A q u)) := by
  apply (((g q u).comp both).mul (moment p (!q) (!u) ha hk hl he he')).congr'
  filter_upwards [start] with x hx
  rw [term,dite_eq_left hx.1,face ha hx.2 hx.1]
  rfl

include ha hk hl he he' g in
lemma first (hh : 0<h) :
    Tendsto (fun b => pair (W a b) p K e h L) future (𝓝 (closed p K a e h A)) := by
  have aux (q u : Bool) : Tendsto (fun b => term (W a b) p q u K e h L) future
      (𝓝 (A q u * cutArm p (a/h) (K 2) (K 3) (!q) (!u) e)) := by
    apply (((g q u).comp (one hh)).mul
      (finish p hk hl (q:= !q) (u:= !u) (div_neg_of_neg_of_pos ha hh) he he')).congr'
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [term,dite_eq_left hh,face ha (mem_Iio.mp hb) hh,returned ha (mem_Iio.mp hb) hh]
    rfl
  have t := tendsto_finsetSum Finset.univ fun q _ =>
    tendsto_finsetSum Finset.univ fun u _ => (aux q u).const_mul (wave p q u h)
  apply (t.const_mul ((h:ℂ)^(9/2:ℂ))).congr'
  filter_upwards [(one hh).eventually (Ioo_mem_nhdsLT ha),self_mem_nhdsWithin] with b hb h0
  exact (divide (W a b) p hk hl he hh
    (by rw [window_eq ha (mem_Iio.mp h0)]; exact hb.1.le)).symm

end MWZ.Wedge
