module
public import Clock.ClosedTime
public import Clock.RealTime
/-! Cancellation of the future Green flux in the closed time path.
All integrals end at the same b < 0. The past cutoff stays fixed here. -/
open Complex Filter Asymptotics Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk
open InIn
abbrev future := 𝓝[<] (0:ℝ)
abbrev bounded (f : Wave) := f =O[future] fun _ => (1:ℝ)
abbrev quad (f : Wave) := f =O[future] fun x => x^2

lemma BoundedSource.bound {a : ℝ} {f : Wave} (h : BoundedSource a f) (ha : a < 0) :
    bounded f := by
  obtain ⟨C,_,h⟩ := h
  apply IsBigO.of_bound C
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)] with x hx hx'
  simpa using h x (le_of_lt hx') hx

lemma quad.times {f g : Wave} (h : quad f) (hg : bounded g) :
    quad (fun x => f x*g x) := by simpa using h.mul hg

lemma bounded.times {f g : Wave} (h : bounded f) (hg : quad g) :
    quad (fun x => f x*g x) := by simpa using h.mul hg

/-- A free light leg and a product of such legs have the same future
value on both branches and the logarithmic derivative vanishes quadratically. -/
structure Jet (f df : Wave) (N : ℂ) : Prop where
  value : quad (fun x => f x - N)
  slope : quad (logDeriv df)
  cont : Continuous f

theorem light_jet (p : ℝ) (s N : ℂ) (hs : s^2=1) :
    Jet (light p s N hs).f (light p s N hs).v N := by
  let z := I*p*s
  have h : Tendsto (fun x : ℝ => z*x) future (𝓝 0) := by
    simpa using ((continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))).const_mul z
  refine ⟨?_,?_,by unfold light plane; dsimp; fun_prop⟩
  · apply IsBigO.of_bound (‖N‖*3*‖z‖^2)
    filter_upwards [h.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1))] with x hx
    rw [show (light p s N hs).f x - N = N*(exp (-(z*x))*(1+z*x)-1) by
      simp only [light,plane,z]; ring_nf,norm_mul]
    apply (mul_le_mul_of_nonneg_left (Taylor _ (le_of_lt hx)) (norm_nonneg N)).trans
    rw [norm_mul,norm_real,norm_pow]
    exact le_of_eq (by ring)
  · have e : bounded (plane p s N) := by
      have h : Continuous (plane p s N) := by unfold plane; fun_prop
      exact ((h.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
    have h2 : quad (fun x => (x:ℂ)^2) := by
      apply IsBigO.of_bound 1
      exact .of_forall fun x => by simp
    apply ((h2.times e).const_mul_left ((p:ℂ)^2)).congr_left
    intro x
    simp only [logDeriv,light]
    ring

lemma Jet.prod {f df g dg : Wave} {N M : ℂ} (h : Jet f df N) (k : Jet g dg M) :
    Jet (f*g) (dprod f g df dg) (N*M) := by
  have hf : bounded f := ((h.cont.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have hg : bounded g := ((k.cont.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  refine ⟨?_,?_,h.cont.mul k.cont⟩
  · apply ((h.value.times hg).add (k.value.const_mul_left N)).congr_left
    intro x
    simp only [Pi.mul_apply]
    ring
  · apply ((h.slope.times hg).add (hf.times k.slope)).congr_left
    intro x
    simp only [logDeriv, dprod]
    ring

def power (z : ℂ) : Wave := fun x => ((-x:ℝ):ℂ)^z
lemma power_deriv (z : ℂ) (x : ℝ) (hx : x < 0) :
    HasDerivAt (power z) (z*power z x/x) x := by
  by_cases h : z = 0
  · unfold power; simp [h]; exact hasDerivAt_const _ _
  have p := (neg_pos.mpr hx).ne'
  apply ((hasDerivAt_ofReal_cpow_const p h).scomp x (hasDerivAt_id' x).neg).congr_deriv
  have hn := ofReal_ne_zero.mpr p
  simp only [power,cpow_sub _ _ hn,cpow_one,neg_smul,one_smul]
  rw [ofReal_neg]
  simp [div_eq_mul_inv,mul_assoc]

lemma power_small (m : ℝ) : Tendsto (fun x : ℝ => power (Δ m) x / x) future (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun x : ℝ => -x) future (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left (nhdsWithin_le_nhds (s := Iio 0))).neg
  have e := (Real.continuousAt_rpow_const 0 (1/2) (Or.inr (by norm_num))).tendsto.comp ht
  rw [Real.zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0)] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h := mem_Iio.mp hx
  change (-x)^((1:ℝ)/2) = ‖power (Δ m) x / x‖
  rw [norm_div,power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr h),norm_real,Real.norm_eq_abs,
    abs_of_neg h,eq_div_iff (neg_pos.mpr h).ne',← Real.rpow_add_one (neg_pos.mpr h).ne']
  norm_num [Δ,ix]


lemma quad.decay {f : Wave} (h : quad f) (m : ℝ) :
    Tendsto (fun x : ℝ => power (Δ m) x / (x:ℂ)^3 * f x) future (𝓝 0) := by
  have t := (isBigO_refl (fun x : ℝ => power (Δ m) x / (x:ℂ)^3) future).norm_right
  have k : (fun x : ℝ => power (Δ m) x / (x:ℂ)^3 * f x) =O[future]
      (fun x : ℝ => ‖power (Δ m) x / (x:ℂ)^3‖ * x^2) := by
    exact t.mul h
  apply k.trans_tendsto
  apply (tendsto_zero_iff_norm_tendsto_zero.mp (power_small m)).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have n := (mem_Iio.mp hx).ne
  simp only [norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg (mem_Iio.mp hx)]
  field_simp

theorem junction_bound {k m a : ℝ} (L : Kernel k (Δ m)) (hm : m ≠ 0)
    {F G : Wave} (hf : BoundedSource a F) (hg : BoundedSource a G) :
    BoundedSource a (junction L F G a L.u L.v) ∧
    BoundedSource a (logDeriv (junction L F G a L.du L.dv)) := by
  obtain ⟨hu,hdu⟩ := free_control L.hu hm a
  obtain ⟨hv,hdv⟩ := free_control L.hv hm a
  refine ⟨(turn_bound hu hv hf).sub (turn_bound hv hu hg),?_⟩
  have h := (turn_bound hdu hv hf).sub (turn_bound hdv hu hg)
  convert h using 1
  ext x : 1
  simp only [logDeriv,junction,turn,Pi.sub_apply]
  ring

/-- The future end of the SK difference. Neither individual flux
has been assumed to tend to zero. -/
theorem late_flux {k m a : ℝ} (L : Kernel k (Δ m)) (hm : m ≠ 0) (ha : a < 0)
    {F G : Wave} (hf : BoundedSource a F) (hg : BoundedSource a G)
    {f df g dg : Wave} {N : ℂ} (jf : Jet f df N) (jg : Jet g dg N) :
    let U := junction L F G a L.u L.v
    let V := junction L F G a L.du L.dv
    Tendsto (fun x => flux (Δ m) (power (Δ m)) f df U V x -
      flux (Δ m) (power (Δ m)) g dg U V x) future (𝓝 0) := by
  intro U V
  obtain ⟨hu,hv⟩ := junction_bound L hm hf hg
  have d := jf.value.sub jg.value
  have s := jf.slope.sub jg.slope
  have h := ((hu.bound ha).times ((d.const_mul_left (Δ m)).add s)).sub
    ((hv.bound ha).times d)
  apply (quad.decay h m).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have nn := ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
  simp only [flux,logDeriv,U,V]
  field_simp
  ring

end Clock.Bulk
