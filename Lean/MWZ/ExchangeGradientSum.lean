module
public import MWZ.ExchangeGradientTerminal
public import MWZ.ExchangeArmTerminal
public import MWZ.ExchangeAbelReconstruct
public import MWZ.LineTotal

/-! Recombine the three measured hard coefficients in the normalization
of Appendix C, restore both heavy-field orientations, and retain both
frequency branches before comparison with the paper. -/
open Complex Filter Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeGradient
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.ExchangeAbel MWZ.ExchangeSqueezed MWZ.ExchangeArm
open MWZ.Moving MWZ.FiniteCollapsed

def mixed (p : Model) (R v : ℝ) :=
  (Clock.M (Attach.d p) (ix p.l) (Δ v) + Clock.N (Attach.d p) (ix p.l) (Δ v) (Attach.bg p)) *
    directValue p R v

def total (p : Model) (R v : ℝ) := directValue p R v + result p R v + mixed p R v

def amplitude (p : Model) := pref p * (I * p.α / (p.Λ:ℂ)^2)

variable {p : Model} {v R q : ℝ}
lemma vertex_total (ha : p.α ≠ 0) (hv : v^2=p.m^2) (R : ℝ) :
    total p R v = V (Attach.d p) (ix p.l) (Δ v) * directValue p R v := by
  obtain ⟨x,y,z,_⟩ := Clock.dictionary p.α p.l p.m v ha hv
  rw [← Clock.vertex_eq (Attach.d p) x y z]
  simp only [total,directValue,result,mixed,Clock.vertex,Clock.C,Attach.d,Attach.bg,
    coupling,Bulk.current,Bulk.move,Model.BG,ofReal_sub,ofReal_one]
  ring

lemma oriented_eq (ha : p.α ≠ 0) (hv : v^2=p.m^2) (j : Vec) (q : ℝ) :
    (q:ℂ)^ix p.l * (amplitude p * (tone v q * total p (mag j) v)) =
    oneWave p j q v := by
  rw [vertex_total ha hv,oneWave,Flux.y_eq,Ray.bulk_coeff p ha hv]
  simp only [amplitude,External.channel,tone,Attach.d,directValue,Triad.factor,SK.PairFlux.contact,
    Moving.size,extNorm,ofReal_add,ofReal_neg,ofReal_div,ofReal_pow]
  ring

def integrated (p : Model) (B : ℂ) (i j s : ℝ → Vec) (U : ℝ → ℝ → ℂ) (q e : ℝ) :=
  readC p B i j s e q + released p B i j s q e + U q e

def oriented (p : Model) (B : ℂ) (i j s : ℝ → Vec) (U : ℝ → ℝ → ℂ) (q : ℝ) :=
  (q:ℂ)^ix p.l * (amplitude p * limUnder pos0 (integrated p B i j s U q))

def sumC (p : Model) (B : ℂ) (i j s : ℝ → Vec) (U : ℝ → ℝ → ℂ) (q : ℝ) :=
  oriented p B i j s U q + conj (oriented p B i j s U q)

def Combined (p : Model) (B : ℂ) (i j s : ℝ → Vec) (U : ℝ → ℝ → ℂ) (R : ℝ) :=
  (∀ v : ℝ, v^2=p.m^2 → Terminal (integrated p B i j s U) v (total p R v)) ∧
    Tendsto (fun q => sumC p B i j s U q -
      ↑(q^(3/2:ℝ) * TeX.squeezedFinite p.α p.Λ p.c p.l p.m R R q)) pos0 (𝓝 0)

theorem combine (ha : p.α ≠ 0) (hr : 0<R) {B : ℂ} {i j s : ℝ → Vec} {U : ℝ → ℝ → ℂ}
    (a : ∀ v : ℝ, v^2=p.m^2 → OrderedDirect p B i j s R v)
    (b : ∀ v : ℝ, v^2=p.m^2 → Ordered p B i j s R v)
    (c : ∀ v : ℝ, v^2=p.m^2 → Terminal U v (mixed p R v)) :
    Combined p B i j s U R := by
  have t (v : ℝ) (hv : v^2=p.m^2) : Terminal (integrated p B i j s U) v (total p R v) :=
    ((a v hv).2.add (b v hv).2.1).add (c v hv)
  refine ⟨t,?_⟩
  have hn : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  have e := Terminal.waveform hn (t p.m rfl) (t (-p.m) (neg_sq _))
  have d := e.const_mul (amplitude p)
  rw [mul_zero] at d
  have r := radial hr
  have y : Tendsto (fun q => oriented p B i j s U q - prediction p (ray R) q) pos0 (𝓝 0) := by
    apply (vanishes p.l d).congr'
    filter_upwards with q
    simp only [prediction,Fintype.sum_bool,index,ite_true,Bool.false_eq_true,ite_false,
      ← oriented_eq ha (v:=p.m) rfl,← oriented_eq ha (neg_sq p.m),r,oriented]
    ring
  have z := y.add (Complex.continuous_conj.continuousAt.tendsto.comp y)
  rw [map_zero,zero_add] at z
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  have k := expectation ha (hr.trans_eq r.symm) (Set.mem_Ioi.mp hq)
  rw [r] at k
  simp only [sumC,Function.comp_apply,map_sub,← k]
  abel

end MWZ.ExchangeGradient
