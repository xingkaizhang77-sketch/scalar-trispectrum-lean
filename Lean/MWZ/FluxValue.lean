module
public import MWZ.FluxMode
import all Clock.OuterCutFuture
/-! At the endpoint of a finite contour the common Wightman moments
include a particular solution. Subtract only that solution in this file. -/
open Complex Filter Set Asymptotics MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Flux
open SoftRetarded
variable {k m v a : ℝ} {f df F G D : Wave} {N : ℂ}

lemma test {U V : Wave} (h : InIn.Free k (Δ m) U V) (hm : m ≠ 0) (j : Jet f df N)
    (v : ℝ) :
    Tendsto (fun x => flux (Δ v) (Bulk.power (Δ v)) f df U V x - N * core v U V x)
      future (𝓝 0) := by
  obtain ⟨u,d⟩ := free_control h hm (-1)
  have z := ((SK.OuterCut.control u).times ((j.value.const_mul_left (Δ v)).add j.slope)).sub
    ((SK.OuterCut.control d).times j.value)
  apply (quad.decay z v).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have n := ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
  simp only [flux,core,Bulk.logDeriv]
  field_simp
  ring

lemma dual (hk : 0 < k) (hm : m ≠ 0) (h : v^2=m^2) :
    Tendsto (core v (vacuum hk hm).v (vacuum hk hm).dv) future (𝓝 (I * conj (coef k (-v)))) := by
  have t := mode_limit (v := -v) hk hm (by rw [neg_sq,h])
  apply ((continuous_star.continuousAt.tendsto.comp t).const_mul I).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have c : conj (Bulk.power (Δ (-v)) x) = Bulk.power (Δ v) x := by
    rw [Bulk.power,Bulk.power,← show conj (Δ (-v)) = Δ v by simp [Δ,ix,map_ofNat],cpow_conj _ _ (by rw [arg_ofReal_of_nonneg (neg_pos.mpr (mem_Iio.mp hx)).le];exact Real.pi_ne_zero.symm),conj_ofReal]
  change I * conj (core (-v) (mode k m) (dmode k m) x) = _
  simp only [core,map_mul,map_sub,map_div₀,c,conj_ofReal,map_pow,
    show conj (Δ (-v)) = Δ v by simp [Δ,ix,map_ofNat],Vacuum.v,Vacuum.dv,vacuum]
  ring

def observed (L : Kernel k (Δ m)) (a : ℝ) (F G : Wave) :=
  flux (Δ v) (Bulk.power (Δ v)) f df
    (junction L F G a L.u L.v) (junction L F G a L.du L.dv)

variable (P : Sol k (Δ m) D)
def finite (H : Vacuum k m) (a : ℝ) (F G : Wave) (v : ℝ) :=
  coef k v * SoftRetarded.coeff P a 0 H.v H.dv F -
  I * conj (coef k (-v)) * SoftRetarded.coeff P a 0 H.u H.du G

lemma split (L : Kernel k (Δ m)) (ha : a < 0) (hf : Bulk.Reg F) (hg : Bulk.Reg G)
    (v x : ℝ) (hx : x < 0) :
    observed (v := v) (f := f) (df := df) L a F G x -
      flux (Δ v) (Bulk.power (Δ v)) f df P.f P.v x =
    flux (Δ v) (Bulk.power (Δ v)) f df L.u L.du x * SoftRetarded.coeff P a x L.v L.dv F -
    flux (Δ v) (Bulk.power (Δ v)) f df L.v L.dv x * SoftRetarded.coeff P a x L.u L.du G := by
  rw [coeff_finite P L.hv hf ha hx,coeff_finite P L.hu hg ha hx]
  have h := L.wr x hx
  have n := ofReal_ne_zero.mpr hx.ne
  have u : L.u x * bracket P L.v L.dv x - L.v x * bracket P L.u L.du x = P.f x := by
    unfold bracket
    field_simp
    linear_combination P.f x * h
  have d : L.du x * bracket P L.v L.dv x - L.dv x * bracket P L.u L.du x = P.v x := by
    unfold bracket
    field_simp
    linear_combination P.v x * h
  simp only [observed,flux,junction,Pi.sub_apply,turn]
  rw [← u,← d]
  ring

theorem finite_value (hk : 0 < k) (hm : m ≠ 0) (ha : a < 0) (h : v^2=m^2)
    (hf : Bulk.Reg F) (hg : Bulk.Reg G) (hF : quad (F-D)) (hG : quad (G-D))
    (j : Jet f df N) :
    let H := vacuum hk hm
    Tendsto (fun x => observed (v := v) (f := f) (df := df) H.kernel a F G x -
      flux (Δ v) (Bulk.power (Δ v)) f df P.f P.v x) future
      (𝓝 (N * finite P H a F G v)) := by
  intro H
  have g := (test H.free hm j v).add ((mode_limit hk hm h).const_mul N)
  have b := (test H.negative hm j v).add ((dual hk hm h).const_mul N)
  have u := coeff_limit P hm H.negative hf hF ha
  have d := coeff_limit P hm H.free hg hG ha
  simp only [zero_add] at g b
  have l := (g.mul u).sub (b.mul d)
  rw [finite,mul_sub,← mul_assoc,← mul_assoc]
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [split P H.kernel ha hf hg v x hx]
  simp only [Vacuum.kernel]
  rw [coeff_finite P H.negative hf ha hx,
    coeff_finite P H.free hg ha hx]
  simp only [H,vacuum,sub_add_cancel]
end MWZ.Flux
