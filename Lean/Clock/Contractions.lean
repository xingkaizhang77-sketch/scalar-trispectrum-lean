module
public import Clock.Abel
public import Clock.Vertices

/-! Integrate both contractions on the original time axis. Kinematic
powers and the Wightman phases have been pulled outside the integrals.
For x=-k₁₂η and k₁=k₂, the derivative contraction is x²/4 times
(1+i a x−x²/2). The tilt changes i a to ε+i a in the polynomial. -/
open Complex MeasureTheory Filter Set
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.InIn

def diff (w : ℝ) (z : ℂ) (x : ℝ) :=
  M (s w) z x * ((x:ℂ)^2/4*(1+z*x+(z*x)^2/2))
def derivative (w : ℝ) (j : ℂ) : Reg :=
  fun e r => ∫ x in r..r⁻¹, diff w (tilt j e) x

lemma contract (x j : ℂ) (hj : j^2 = -1) :
    x^2/4*((1+j*x/2)^2-(x/2)^2) = x^2/4*(1+j*x+(j*x)^2/2) := by
  ring_nf
  rw [hj]
  ring

lemma pos {a x : ℝ} (ha : 0 < a) (hb : a < 1) (hx : x ∈ uIcc a a⁻¹) : 0 < x := by
  have h : a ≤ a⁻¹ := by rw [← one_div,le_div_iff₀ ha]; nlinarith
  exact ha.trans_le ((uIcc_of_le h ▸ hx : x ∈ Icc a a⁻¹).1)

def dv (w : ℝ) (z : ℂ) :=
  (z^(-(s w+2))*Gamma (s w+2) + z*(z^(-(s w+2+1))*Gamma (s w+2+1)) +
    z^2/2*(z^(-(s w+2+1+1))*Gamma (s w+2+1+1)))/4

lemma diff_eval (w : ℝ) (j : ℂ) (hj : j.re = 0) (hi : j.im ≠ 0) :
    Evaluates (derivative w j) (dv w j) := by
  refine ⟨fun e => dv w (tilt j e),?_,?_⟩
  · intro e he
    let z := tilt j e
    have hz : 0 < z.re := by simp [z,tilt,hj,he]
    have h (y : ℂ) (hy : 0 < y.re) :=
      time_limit hy hz (tendsto_id (x := 𝓝[>] (0:ℝ))) tendsto_inv_nhdsGT_zero
    have a := h (s w+2) (by norm_num [s,ix])
    have b := h (s w+2+1) (by norm_num [s,ix])
    have c := h (s w+2+1+1) (by norm_num [s,ix])
    apply (((a.add (b.const_mul z)).add (c.const_mul (z^2/2))).div_const 4).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with r hr hs
    have im (y : ℂ) : IntervalIntegrable (M y z) volume r r⁻¹ :=
      ((Mcont y z).mono (fun _ hx => pos hr hs hx)).intervalIntegrable
    simp only [id_eq]
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (im _) ((im _).const_mul _),
      ← intervalIntegral.integral_add ((im _).add ((im _).const_mul _)) ((im _).const_mul _),
      ← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x hx
    have h' := pos hr hs hx
    change _ = diff w z x
    simp only [diff, show s w+2=s w+1+1 by ring, succM _ _ _ h']
    ring
  · have h : ContinuousAt (fun z => dv w z) j := by
      unfold dv
      have hc (v : ℂ) : ContinuousAt (fun z : ℂ => z^(-v)*Gamma v) j :=
        (continuousAt_id.cpow continuousAt_const (mem_slitPlane_iff.mpr (.inr hi))).mul continuousAt_const
      exact (((hc _).add (continuousAt_id.mul (hc _))).add
        (((continuousAt_id.pow 2).div_const _).mul (hc _))).div_const _
    apply h.tendsto.comp
    simpa using! ((continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).add_const j

def factor (w : ℝ) : ℂ := ((w:ℂ)^2+9/4)/2
lemma dv_eq (w : ℝ) (j : ℂ) (hj : j^2 = -1) :
    dv w j = factor w * value w (1/4) 0 j := by
  have hn : j ≠ 0 := by intro h; simp [h] at hj
  have h : 0 < (s w+2).re := by norm_num [s,ix]
  have k : 0 < (s w+2+1).re := by norm_num [s,ix]
  have cp (a : ℂ) : j^(-(a+1)) = j^(-a)/j := by
    rw [show -(a+1) = -a-1 by ring,cpow_sub _ _ hn,cpow_one]
  have e : j^(-(s w+2)) = -j^(-s w) := by
    rw [show -(s w+2) = -s w-2 by ring,cpow_sub _ _ hn,cpow_ofNat,hj]
    ring
  have v : factor w = -s w*(s w+3)/2 := by
    unfold factor s ix
    ring_nf
    rw [I_sq]
    ring
  unfold dv value
  rw [Gamma_add_one (s w+2+1) (ne_of_apply_ne Complex.re (by simpa using k.ne')),
    Gamma_add_one (s w+2) (ne_of_apply_ne Complex.re (by simpa using h.ne')),
    cp (s w+2+1),cp (s w+2),e,v]
  field_simp [s_ne w]
  ring
end Clock.InIn
