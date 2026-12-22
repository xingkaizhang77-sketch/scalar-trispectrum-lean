module
public import MWZ.CommonBCCurve
public import MWZ.CommonABDLine
/-! For the charged convolution the observation time is fixed at b<0.
The Abel-switched real calculation is compared to the ordered two-ray
complex integral before this surface moves. -/
open Complex hiding eta
open Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonRay
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.BDOrderBC MWZ.LogPlane
open MWZ.CommonTransport (Kernel)
variable {U V : Kernel} {F G : Hol} {W : Wave} {r : ℝ}
open MWZ.CommonBC
variable {m : ℝ} {j : Vec} {K : Mom} {q : ℝ}

variable {Y M : Bool → Wave} {S : Bool → Hol}
set_option maxHeartbeats 700000

def anchored (p : Model) (k : ℝ) (a : Bool) (S : Bool → Hol) (b : ℝ) :=
  green p k a S (gap p k a S b)

lemma anchor_limit (hk : 0<k) (hs : ∀ d, Lift d r (Y d) (S d)) (hr : r<0)
    (p : Model) (a : Bool) :
    ∀ᶠ θ in pos0, ∀ b z, Tendsto (fun T => ordered p k a S θ T b z)
      atBot (𝓝 (anchored p k a S b z)) := by
  have v := (small_mode p a hk).density (hs a)
  have w := (other_mode p a hk).density (hs (!a))
  have m (U : Hol) (d : Bool) (h : Differentiable ℂ (vol U)) (θ : ℝ)
      (j : Tendsto (fun T => contour d U θ T (-1)) atBot
        (𝓝 (BDOrderBC.tail d (vol U) (LogPlane.edge (-1))))) :
      Tendsto (fun T : ℝ => prim (vol U) (pt d (Real.log (-T)) θ)) atBot
        (𝓝 (bd d (vol U))) := by
    simp_rw [contour_eq h,BDOrderBC.tail] at j
    simpa only [sub_sub_cancel] using
      (tendsto_const_nhds (x:=prim (vol U) (LogPlane.edge (-1)))).sub j
  filter_upwards [v.ray (by linarith),w.ray (by linarith)] with θ h i
  have j := m _ _ v.grade.time.diff θ (h (-1))
  have l := m _ _ w.grade.time.diff θ (i (-1))
  intro b z
  simp_rw [order_shape hk hs p a]
  exact (((tendsto_const_nhds.sub j).const_mul _).sub_const _).add
    ((tendsto_const_nhds.add l).const_mul _)

lemma clipped (hk : 0<k) (hs : ∀ d, Lift d r (Y d) (S d)) (p : Model) (a : Bool)
    (hx : x≤b) (hb : b<0) {T : ℝ} (hT : T≤x) (e : ℝ) (he : 0<e) :
    (∫ y in T..b, CommonBC.part p k a x Y e y) =
    leftMode p a k x * (∫ y in T..x, damping e (-y)*density (rightMode p a k) (Y a) y) -
    rightMode p a k x * (∫ y in T..x, damping e (-y)*density (leftMode p a k) (Y (!a)) y) +
    rightMode p a k x * (∫ y in Ioc x b, damping e |y| *
      gapWave (leftMode p a k) (Y a) (Y (!a)) y) := by
  let L := leftMode p a k
  let R := rightMode p a k
  let f := density R (Y a)
  let g := density L (Y (!a))
  let d := gapWave L (Y a) (Y (!a))
  have n := hx.trans_lt hb
  have m := hT.trans_lt n
  have i {W : Wave} (h : Reg W) : IntegrableOn (fun y => damping e (-y)*W y) (Ioc T x) := by
    have s := weighted_int ((h.mono (negInterval m n)).intervalIntegrable (μ:=volume)).1 he
    apply s.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [abs_of_neg (hy.2.trans_lt n)]
  have l := i ((small_mode p a hk).density (hs a)).reg
  have j := i ((other_mode p a hk).density (hs (!a))).reg
  have u : d = fun y => density L (Y a) y - g y := by
    funext y
    simp only [d,g,gapWave,density,mul_sub,sub_div]
  have v : Reg d := by
    rw [u]
    exact ((large_mode p a hk).density (hs a)).reg.sub ((other_mode p a hk).density (hs (!a))).reg
  have w := weighted_int ((v.mono (negInterval n hb)).intervalIntegrable (μ:=volume)).1 he
  have h1 : (fun y => L x * (damping e (-y)*f y) - R x * (damping e (-y)*g y))
      =ᵐ[volume.restrict (Ioc T x)] CommonBC.part p k a x Y e := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [CommonBC.part,vertex_before p k a x Y hy.2,abs_of_neg (hy.2.trans_lt n)]
    unfold L R f g; ring
  have h2 : (fun y => R x * (damping e |y| * d y))
      =ᵐ[volume.restrict (Ioc x b)] CommonBC.part p k a x Y e := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [CommonBC.part,vertex_after p k a x Y hy.1]
    unfold R d L; ring
  have u₁ := ((l.const_mul (L x)).sub (j.const_mul (R x))).congr h1
  have u₂ := (w.const_mul (R x)).congr h2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr u₁)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr u₂)]
  simp only [intervalIntegral.integral_of_le hT,intervalIntegral.integral_of_le hx,
    ← integral_congr_ae h1,← integral_congr_ae h2,
    integral_const_mul]
  dsimp only [f,g,L,R,d]
  rw [integral_sub (l.const_mul _) (j.const_mul _),integral_const_mul,integral_const_mul]

lemma span_bridge (hk : 0<k) (hs : ∀ d, Lift d r (Y d) (S d))
    (p : Model) (a : Bool) (hx : x≤b) (hb : b<0) :
    let d := gapWave (leftMode p a k) (Y a) (Y (!a))
    IntegrableOn d (Ioc x b) ∧
    (∫ y in Ioc x b, d y) = gap p k a S b - gap p k a S x := by
  intro d
  let L := leftMode p a k
  have n := hx.trans_lt hb
  have z : d = fun y => density L (Y a) y - density L (Y (!a)) y := by
    funext y
    simp only [d,L,gapWave,density,mul_sub,sub_div]
  have l := ((large_mode p a hk).density (hs a))
  have j := ((other_mode p a hk).density (hs (!a)))
  have i := (l.reg.mono (negInterval n hb)).intervalIntegrable (μ:=volume)
  have t := (j.reg.mono (negInterval n hb)).intervalIntegrable (μ:=volume)
  rw [z,← intervalIntegral.integral_of_le hx,intervalIntegral.integral_sub i t]
  refine ⟨(i.sub t).1,?_⟩
  rw [l.ftc n hb,j.ftc n hb]
  unfold BDOrderBC.gap outgoing
  ring

lemma anchor_edge (hk : 0<k) (hs : ∀ d, Lift d r (Y d) (S d)) (hr : r<0)
    (hx : x≤b) (hb : b<0) {Z : ℂ} (h : Valid p k a b Y x Z) :
    anchored p k a S b (LogPlane.edge x) = Z := by
  have n := hx.trans_lt hb
  have l := ((small_mode p a hk).density (hs a))
  have j := ((other_mode p a hk).density (hs (!a)))
  obtain ⟨f,m,w⟩ := l.switched (by linarith) n
  obtain ⟨g,v,s⟩ := j.switched (by linarith) n
  obtain ⟨i,c⟩ := span_bridge hk hs p a hx hb
  have z := (((m.const_mul (leftMode p a k x)).sub (v.const_mul (rightMode p a k x))).add
    ((weighted_zero i).const_mul (rightMode p a k x)))
  rw [c] at z
  have Q := tendsto_nhds_unique (z.congr' (f₂ := CommonBC.cut p k a b Y x) (by
    filter_upwards [w,s,self_mem_nhdsWithin] with e we se he
    apply tendsto_nhds_unique _ (h.ordinary he)
    apply (((we.const_mul (leftMode p a k x)).sub (se.const_mul (rightMode p a k x))).add
      tendsto_const_nhds).congr'
    filter_upwards [eventually_le_atBot x] with T hT
    exact (clipped hk hs p a hx hb hT e he).symm)) h.limit
  rw [anchored,BDOrderBC.green,large_real p a hk n,(small_mode p a hk).real x n,← Q]
  unfold BDOrderBC.gap outgoing incoming BDOrderBC.tail
  ring

end MWZ.CommonRay
