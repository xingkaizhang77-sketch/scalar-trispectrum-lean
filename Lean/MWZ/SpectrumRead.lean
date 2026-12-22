module
public import MWZ.SpectrumOrder
/-! Recover the two complex harmonics by first taking the final surface
to zero, then removing damping and finally sending the initial surface back. -/
open Complex Filter Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.FiniteCollapsed MWZ.Moving
variable (p : Model) (K : Mom) (hj : 0<mag (K 1)) (hk : 0<mag (K 2)) (hl : 0<mag (K 3))
  (q u : Bool) {h : ℝ}

def early (a : ℝ) :=
  Flux.one p.m u (Flux.atStart p hj q a) (out p (K 3) (!q))

def finalCoeff :=
  Flux.one p.m u (Flux.residue p (mag (K 1)) q) (out p (K 3) (!q))

lemma initial (a : ℝ) :
    early p K hj q u a = left p hj q a u * sumAt (index p.m (!u)) (out p (K 3) (!q)) := by
  rw [early,Flux.weights]
  · rfl
  · simp [Flux.atStart,Flux.spread,Moving.phase,MWZ.sign]

include hk hl in
theorem at_end (a : ℝ) (eq : mag (K 2) = mag (K 3)) (hz : K 2 + K 3 = 0) :
    Evaluates (coeff p K hj a q u) (early p K hj q u a) := by
  rw [initial]
  exact (evaluate p hk hl (!q) eq hz (!u)).scale _

theorem at_start (hlam : 0<p.l) :
    Tendsto (early p K hj q u) atBot (𝓝 (finalCoeff p K q u)) := by
  simp only [funext (initial p K hj q u),left,finalCoeff,Flux.weights u _ _ (Flux.neg p q _)]
  exact ((Flux.past p hj q true hlam (index p.m u)).const_mul _).mul_const _

def stages (a h : ℝ) := ∑ b : Bool, ∑ r : Bool, wave p b r h * early p K hj b r a
def released (h : ℝ) := ∑ b : Bool, ∑ r : Bool, wave p b r h * finalCoeff p K b r

include hk hl in
theorem first (a h : ℝ) (eq : mag (K 2) = mag (K 3)) (hz : K 2 + K 3 = 0) :
    Evaluates (profile p K hj a h) (stages p K hj a h) := by
  have v (b r : Bool) := (at_end p K hj hk hl b r a eq hz).scale (wave p b r h)
  unfold profile
  simp only [stages,Fintype.sum_bool]
  exact ((v true true).add (v true false)).add ((v false true).add (v false false))

theorem second (hlam : 0<p.l) (h : ℝ) :
    Tendsto (fun a => stages p K hj a h) atBot (𝓝 (released p K h)) :=
  tendsto_finsetSum Finset.univ fun b _ => tendsto_finsetSum Finset.univ fun r _ =>
    (at_start p K hj b r hlam).const_mul _

lemma lower_wave (h : ℝ) : wave p false u h = (h:ℂ)^ix (p.l - index p.m u) := by
  rw [wave,Flux.index_not,← sub_eq_add_neg]
  rfl

lemma upper_wave (hh : 0<h) : wave p true (!u) h = conj (wave p false u h) := by
  rw [lower_wave,wave,Bool.not_not,show Split.freq p (!true) = -p.l by rfl,
    show ix (-p.l + index p.m u) = conj (ix (p.l-index p.m u)) by simp [ix];ring,
    cpow_conj _ _ (by rw [arg_ofReal_of_nonneg hh.le]; exact Real.pi_ne_zero.symm),conj_ofReal]

def pair (h : ℝ) :=
  let z := (h:ℂ)^ix (p.l-index p.m u) * Trace.mode p K u
  z + conj z

include hj hl in
theorem paired (hh : 0<h) :
    wave p false u h * finalCoeff p K false u +
    wave p true (!u) h * finalCoeff p K true (!u) = pair p K u h := by
  have e : finalCoeff p K false u = Trace.mode p K u := Flux.exact_phase p hj hl u
  have f : finalCoeff p K true (!u) = conj (Trace.mode p K u) := by
    rw [← e]
    exact Flux.reverse p hj hl u
  rw [upper_wave p u hh,e,f,lower_wave]
  simp [pair]

include hj hl in
theorem identify (hh : 0<h) : released p K h = ∑ b : Bool, pair p K b h := by
  simp only [released,← paired p K hj hl _ hh,Fintype.sum_bool,Bool.not_false,Bool.not_true]
  abel
end MWZ.Spectrum
