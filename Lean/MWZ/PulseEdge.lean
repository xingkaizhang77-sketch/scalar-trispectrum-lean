module
public import MWZ.PulseMean
/-! Keep the first two powers at each of the light frequencies. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pulse
open Clock.Bulk.SK.Initial MWZ.Original.Bridge.Past MWZ.Moving
variable {k m s : ℝ} {u du v dv : Wave}
set_option maxHeartbeats 2000000
variable (l : ℝ)

def left (l k d t : ℝ) : ℂ :=
  (k:ℂ)^2 + (ix l-1)*(((t:ℂ)^2)⁻¹-I*k*d*(t:ℂ)⁻¹)
def right (k d t : ℝ) : ℂ := (t:ℂ)⁻¹-I*k*d

def coeff (l k s d : ℝ) (u v dv : Wave) (t : ℝ) :=
  left l k d t * (H u t*H v t-normPair k) +
  right k d t * (H u t*Initial.J v dv t-I*k*s*normPair k) +
  (ix l-1)*normPair k*((t:ℂ)^2)⁻¹

lemma decay {d : ℝ}
    (A : Decays (fun t => H u t * H v t-normPair k))
    (B : Decays (fun t => H u t*Initial.J v dv t-I*k*s*normPair k)) :
    Decays (coeff l k s d u v dv) := by
  have w := (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  simp only [ofReal_inv,ofReal_zero] at w
  have q := w.pow 2
  simp only [inv_pow,zero_pow (by decide : 2 ≠ 0)] at q
  have a := (((q.sub (w.const_mul (I*k*d))).const_mul (ix l-1)).const_add
    ((k:ℂ)^2)).isBigO_one ℝ
  have b := (w.sub_const (I*k*d)).isBigO_one ℝ
  have c : Decays (fun t => ((t:ℂ)^2)⁻¹) := by
    apply IsBigO.of_bound 1
    filter_upwards with t
    simp [norm_pow]
  have z := (a.mul A).add (b.mul B)
  simp only [one_mul] at z
  exact z.add (c.const_mul_left ((ix l-1)*normPair k))

theorem small {f : Wave} (a : Decays f) (m ω : ℝ) :
    Tendsto (fun t => tone (Δ m) ω t * f t) atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := a.bound
  have b := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).const_mul C
  rw [mul_zero] at b
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ b
  filter_upwards [h,eventually_gt_atTop 0] with t ht hp
  rw [norm_mul,size _ _ hp]
  apply (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hp.le _)).trans
  rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0<(t^2)⁻¹),show (Δ m).re=3/2 by norm_num [Δ,ix],
    show -(1/2:ℝ) = 3/2 + (-((2:ℕ):ℝ)) by norm_num, Real.rpow_add hp,Real.rpow_neg hp.le,Real.rpow_natCast]
  exact le_of_eq (by ring)

lemma bracket {d : ℝ} (hd : (d:ℂ)^2=1) {t : ℝ} (ht : 0<t) :
    earlyBracket l (Bulk.external k d hd) v dv (-t) =
    extNorm k * tone (ix l) (k*d) t *
      (left l k d t * H v t + right k d t * Initial.J v dv t) := by
  have n := ofReal_ne_zero.mpr ht.ne'
  simp only [earlyBracket,Bulk.external,light,plane,Bulk.power,tone,neg_neg,ofReal_neg,
    left,right,H,Initial.J,ofReal_mul,
    show -I*k*d*(-(t:ℂ))=I*((k:ℂ)*d)*t by ring]
  field_simp
  ring

end MWZ.Pulse
