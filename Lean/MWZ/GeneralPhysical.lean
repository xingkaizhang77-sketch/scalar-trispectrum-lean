module
public import MWZ.GeneralBSignal
public import MWZ.GeneralScale
/-! Specify the physical fourth momentum first. Measuring momenta in
units of the limiting total hard energy neither fixes the hard sum at
positive soft momentum nor restricts any direction. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.GeneralB
open MWZ.Window MWZ.Spectrum MWZ.ExchangeSingle
variable {D : Central.Data} {p : Model} {X : ℝ → Mom}

structure Dimensional (D : Central.Data) (X : ℝ → Mom) : Prop where
  conserved : ∀ᶠ r in pos0, Conserved (X r)
  soft : ∀ᶠ r in pos0, mag (X r 3) = r
  first : Tendsto (fun r => mag (X r 0)) pos0 (𝓝 D.y)
  second : Tendsto (fun r => mag (X r 1)) pos0 (𝓝 D.z)
  third : Tendsto (fun r => mag (X r 2)) pos0 (𝓝 D.x)

def normalized (D : Central.Data) (X : ℝ → Mom) (q : ℝ) (n : ℕ) : Vec :=
  (total D)⁻¹ • X (total D*q) n

def fourth (D : Central.Data) (X : ℝ → Mom) (q : ℝ) := normalized D X q 3

lemma rescale {r : ℝ} (h : 0<r) : Tendsto (fun q => r*q) pos0 pos0 := by
  have a := (show Tendsto id pos0 (𝓝 0) from nhdsWithin_le_nhds).const_mul r
  rw [mul_zero] at a
  apply tendsto_inf.2
  refine ⟨a,tendsto_principal.mpr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with q hq using mul_pos h (mem_Ioi.mp hq)

lemma norm_unit (D : Central.Data) (x : Vec) : mag ((total D)⁻¹ • x) = mag x / total D := by
  have h : 0<total D := add_pos (add_pos D.hx D.hy) D.hz
  have s : scalar ((total D)⁻¹ • x) ((total D)⁻¹ • x) = ((total D)⁻¹)^2 * scalar x x := by
    simp only [scalar,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [mag, s,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),div_eq_mul_inv,mul_comm]
  rfl

lemma Dimensional.path (h : Dimensional D X) :
    Path D (normalized D X) (fourth D X) := by
  have l : 0<total D := add_pos (add_pos D.hx D.hy) D.hz
  have r := rescale l
  constructor
  · filter_upwards [r.eventually h.soft] with q u
    rw [fourth,normalized,norm_unit,u,mul_div_cancel_left₀ _ l.ne']
  · filter_upwards [r.eventually h.conserved] with q u
    unfold Conserved at u
    rw [fourth,normalized,normalized,normalized,normalized,← smul_add,← smul_add,← smul_add,u,smul_zero]
  · simp only [normalized,norm_unit]
    exact (h.first.comp r).div_const _
  · simp only [normalized,norm_unit]
    exact (h.second.comp r).div_const _
  · simp only [normalized,norm_unit]
    exact (h.third.comp r).div_const _

def dimensionalValue (D : Central.Data) (p : Model) (X : ℝ → Mom) (r : ℝ) : ℝ :=
  ExchangeSingle.observable D p p.BG (frame (normalized D X) (fourth D X)) (r/total D)

def PhysicalResult (D : Central.Data) (p : Model) (X : ℝ → Mom) : Prop :=
  Path D (normalized D X) (fourth D X) ∧
  Tendsto (fun r => dimensionalValue D p X r -
    (r/total D)^(3/2:ℝ) * TeX.singleFinite p.α p.Λ p.c p.l p.m D.x D.y D.z r) pos0 (𝓝 0)

theorem measured {g : Action.Grad} {pot : Wave}
    (v : General.Inputs D p g pot) (h : Dimensional D X) : PhysicalResult D p X := by
  have l : 0<total D := add_pos (add_pos D.hx D.hy) D.hz
  refine ⟨h.path,?_⟩
  apply ((signal v h.path).finite.comp (rescale (inv_pos.mpr l))).congr
  intro r
  simp only [Function.comp_apply, target,dimensionalValue,mul_inv_cancel_left₀ l.ne',
    div_eq_mul_inv, mul_comm r (total D)⁻¹]

end MWZ.GeneralB
