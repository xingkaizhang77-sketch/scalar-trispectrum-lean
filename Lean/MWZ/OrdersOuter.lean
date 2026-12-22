module
public import MWZ.OrdersWindowB
import all Clock.OuterCutLimit
/-! The extra integration variable preceding the final source mean in (b),(c).
The source interval stays fixed while the two external endpoints are removed. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum (pos0)
theorem Proven.onWindow {F G : Field} {x : ℂ} {cap : ℝ} (H : ℝ) (hL : cap<0) (j : Proven F x)
    (u : ∀ e, 0<e → ∀ T r, T<H → cap<r → r<0 → F e (T,r) = G e (T,r)) :
    Proven G x := by
  constructor
  · obtain ⟨L,h,t⟩ := j.1
    refine ⟨L,h,?_⟩
    filter_upwards [t,self_mem_nhdsWithin] with e g he
    obtain ⟨l,a,b⟩ := g
    refine ⟨l,a,?_⟩
    filter_upwards [b,eventually_lt_atBot H] with T c d
    apply c.congr'
    filter_upwards [Ioo_mem_nhdsLT hL] with r hr using u e he T r d hr.1 hr.2
  · obtain ⟨L,h,t⟩ := j.2
    refine ⟨L,h,?_⟩
    filter_upwards [t,self_mem_nhdsWithin] with e g he
    obtain ⟨l,a,b⟩ := g
    refine ⟨l,a,?_⟩
    filter_upwards [b,Ioo_mem_nhdsLT hL] with r c d
    exact c.congr' ((eventually_lt_atBot H).mono fun T hT => u e he T r hT d.1 d.2)
  · obtain ⟨L,h,t⟩ := j.3
    refine ⟨L,h,?_⟩
    filter_upwards [t,Ioo_mem_nhdsLT hL] with r g d
    obtain ⟨l,a,b⟩ := g
    refine ⟨l,a,?_⟩
    filter_upwards [b,self_mem_nhdsWithin] with e c he
    exact c.congr' ((eventually_lt_atBot H).mono fun T hT => u e he T r hT d.1 d.2)

  · obtain ⟨L,h,t⟩ := j.joint
    refine ⟨L,h,?_⟩
    filter_upwards [t,self_mem_nhdsWithin] with e g he
    apply g.congr'
    exact eventually_prod_iff.mpr ⟨_,eventually_lt_atBot H,_,
      (show ∀ᶠ r in future, r ∈ Ioo cap 0 from Ioo_mem_nhdsLT hL),
        fun {T} a {r} b => u e he T r a b.1 b.2⟩


namespace Outermost
open Clock.Bulk.SK.OuterCut
variable {r m : ℝ} (c : Cutoffs) (H : Vacuum r m) (F G : Wave)

def outer : Field := fun e w =>
    ∫ T in -c.a..-w.1, weightAt e T * raw c H.kernel F G T w.2

theorem regular (hab : c.a ≤ c.b) (hf : Bulk.Reg F) (hg : Bulk.Reg G) (hm : m ≠ 0) :
    Four (outer c H F G) (source c r m F G) := by
  have hr := neg_pos.mpr c.ha
  let A := OuterCut.inner c H.kernel.u F - OuterCut.inner c H.kernel.u G
  let B := OuterCut.inner c H.kernel.v F - OuterCut.inner c H.kernel.v G
  let C := OuterCut.inner c H.kernel.v F
  let D := -OuterCut.inner c H.kernel.u G
  let Q := source c r m F G
  have hd : Tendsto (fun e => damping e (-c.a)) pos0 (𝓝 1) := by
    have h : Continuous (fun e => damping e (-c.a)) := by unfold damping;fun_prop
    simpa [damping] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have u : Proven (fun e w => ∫ T in -c.a..-w.1, weightAt e T) 1 := by
    refine Opened (f:=fun e t => ∫ T in -c.a..-t, weightAt e T) ?_ hd
    intro e he
    rw [←weight_mass hr he]
    exact intervalIntegral_tendsto_integral_Ioi _ (weight_int hr he) tendsto_neg_atBot_atTop
  have v : Proven (fun e w => ∫ T in -c.a..-w.1, weightAt e T * initial H.kernel A B T) 0 :=
    Opened (f:=fun e t => ∫ T in -c.a..-t, weightAt e T * initial H.kernel A B T)
      (fun e he => intervalIntegral_tendsto_integral_Ioi _ (initial_int H A B hr he)
        tendsto_neg_atBot_atTop) (initial_zero H A B hr)
  have z := (u.mul (fixed Q)).add ((v.sub (u.mul (Closing (boundary_zero H.kernel C D hm)))).scale
    ((2*Δ m)⁻¹))
  rw [one_mul,mul_zero,sub_zero,mul_zero,add_zero] at z
  apply Proven.four
  refine z.onWindow c.a c.hb ?_
  intro e he T b hT hb hn
  have k : -c.a ≤ -T := neg_le_neg hT.le
  have w : IntervalIntegrable (weightAt e) volume (-c.a) (-T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le k).mpr ((weight_int hr he).mono_set Ioc_subset_Ioi_self)
  have g : IntervalIntegrable (fun t => weightAt e t * initial H.kernel A B t) volume (-c.a) (-T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le k).mpr
      ((initial_int H A B hr he).mono_set Ioc_subset_Ioi_self)
  let U := boundary H.kernel C D b
  dsimp only [outer]
  rw [←intervalIntegral.integral_mul_const,←intervalIntegral.integral_mul_const,
    ←intervalIntegral.integral_sub g (w.mul_const U),←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (w.mul_const Q) ((g.sub (w.mul_const U)).const_mul _)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le k] at hx
  dsimp only
  rw [finite c H.kernel F G hab hf hg hx.1 hb.le hn]
  unfold Q OuterCut.lower OuterCut.upper U A B C D
  ring

theorem complete (hab : c.a ≤ c.b) (hf : ContinuousOn F (Icc c.a c.b))
    (hg : ContinuousOn G (Icc c.a c.b)) (hm : m ≠ 0) :
    Four (outer c H F G) (source c r m F G) := by
  have h {K : Wave} (hk : ContinuousOn K (Icc c.a c.b)) : Bulk.Reg (OuterCut.extend c K) :=
    (hk.comp_continuous (show Continuous (clip c.a c.b) by unfold clip;fun_prop)
      (clipped c hab)).continuousOn
  have eq : outer c H (OuterCut.extend c F) (OuterCut.extend c G) = outer c H F G := by
    funext e w
    simp only [outer,raw_extend c F G H.kernel hab]
  simpa only [eq,source_extend c F G r m hab] using regular c H _ _ hab (h hf) (h hg) hm
end Outermost
end MWZ.Orders
