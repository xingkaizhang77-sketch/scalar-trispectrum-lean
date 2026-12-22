module
public import Clock.Past
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! From the canonical vacuum in the asymptotic past to the Wronskian
and the two ordered kernels. η is conformal time, a = −1/η. -/
open Complex Set Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Bulk
open InIn

def incomingNorm (k : ℝ) : ℂ := -1/(Real.sqrt (2*k):ℂ)

/-- The canonical positive-frequency data of the rescaled field, with
the constant phase fixed to the convention in (2.13). -/
structure Vacuum (k m : ℝ) where
  u : Wave
  du : Wave
  pos : 0 < k
  free : Free k (Δ m) u du
  field : Tendsto (fun x : ℝ => u x/x * exp (ix k*x)) atBot (𝓝 (incomingNorm k))
  velocity : Tendsto (fun x : ℝ => du x/x * exp (ix k*x)) atBot (𝓝 (-ix k*incomingNorm k))

namespace Vacuum
variable {k m : ℝ} (h : Vacuum k m)

def v : Wave := fun x => I*conj (h.u x)
def dv : Wave := fun x => I*conj (h.du x)

theorem negative : Free k (Δ m) h.v h.dv := by
  refine ⟨fun x hx => (h.free.d x hx).star.const_mul I,?_⟩
  intro x hx
  apply ((h.free.dd x hx).star.const_mul I).congr_deriv
  simp only [v,dv,potential,Δ,ix,star_def,map_div₀,map_add,map_sub,
    map_mul,map_pow,map_ofNat,conj_ofReal,conj_I]
  ring

lemma posData : BDData k 1 h.u h.du := by
  refine ⟨incomingNorm k,?_,?_⟩
  · simpa [freq,ix,mul_comm] using h.field
  · simpa [freq,ix,mul_comm] using h.velocity

private lemma dual {u : Wave} {c : ℂ} (f : Tendsto (fun x : ℝ => u x/x * exp (ix k*x))
    atBot (𝓝 c)) :
    Tendsto (fun x : ℝ => (I*conj (u x))/x * exp (-ix k*x)) atBot (𝓝 (I*conj c)) := by
  have e := (continuous_star.continuousAt.tendsto.comp f).const_mul I
  simpa only [Function.comp_def,star_def,map_mul,map_div₀,← exp_conj,conj_ofReal,
    show conj (ix k) = -ix k by simp [ix],mul_assoc,mul_div_assoc] using e

lemma negData : BDData k (-1) h.v h.dv := by
  refine ⟨I*conj (incomingNorm k),?_,?_⟩
  · simpa [v,freq,ix,mul_comm] using dual h.field
  · have e := dual h.velocity
    simp only [map_mul,map_neg,show conj (ix k) = -ix k by simp [ix],neg_neg] at e
    simpa [dv,freq,ix,mul_assoc,mul_comm,mul_left_comm] using e

def W (x : ℝ) := (h.du x*h.v x - h.dv x*h.u x)/(x:ℂ)^2

lemma W_deriv {x : ℝ} (hx : x < 0) : HasDerivAt h.W 0 x := by
  have n := ofReal_ne_zero.mpr hx.ne
  apply ((((h.free.dd x hx).mul (h.negative.d x hx)).sub
    ((h.negative.dd x hx).mul (h.free.d x hx))).div ((dreal x).pow 2) (pow_ne_zero _ n)).congr_deriv
  simp only [Pi.pow_apply,Pi.sub_apply,Pi.mul_apply]
  field_simp
  ring

lemma W_limit : Tendsto h.W atBot (𝓝 1) := by
  have lim := (h.velocity.mul (dual h.field)).sub ((dual h.velocity).mul h.field)
  have hk := h.pos
  have e : (Real.sqrt (2*k):ℂ)^2 = 2*k := by exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2*k)
  have a : -ix k*incomingNorm k*(I*conj (incomingNorm k)) -
      I*conj (-ix k*incomingNorm k)*incomingNorm k = 1 := by
    have n : (Real.sqrt (2*k):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    simp only [ix,incomingNorm,map_mul,map_neg,map_div₀,conj_I,conj_ofReal,map_one]
    field_simp
    rw [e]
    ring_nf
    simp [I_sq]
  rw [a] at lim
  apply lim.congr'
  refine .of_forall fun x => ?_
  have z : exp (ix k*x)*exp (-ix k*x)=1 := by rw [← exp_add,neg_mul,add_neg_cancel,exp_zero]
  unfold W v dv
  linear_combination (h.du x * (I*conj (h.u x)) - I*conj (h.du x)*h.u x)/(x:ℂ)^2 * z

theorem wronskian (x : ℝ) (hx : x < 0) :
    h.du x*h.v x - h.dv x*h.u x = (x:ℂ)^2 := by
  have t : Tendsto (fun _ : ℝ => h.W x) atBot (𝓝 1) := by
    apply h.W_limit.congr'
    filter_upwards [eventually_lt_atBot 0] with y hy
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := h.W) (f' := fun _ => 0) (a := y) (b := x)
      (fun _ hu => h.W_deriv (negInterval hy hx hu)) intervalIntegrable_const
    exact (sub_eq_zero.mp (by simpa using e.symm)).symm
  have e := tendsto_nhds_unique tendsto_const_nhds t
  simpa using (div_eq_iff (pow_ne_zero 2 (ofReal_ne_zero.mpr hx.ne))).mp e

def kernel : Kernel k (Δ m) := ⟨h.u,h.v,h.du,h.dv,h.free,h.negative,h.wronskian,0,0⟩

end Vacuum
end Clock.Bulk
