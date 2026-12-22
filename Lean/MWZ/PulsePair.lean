module
public import MWZ.FieldSeparate
import all Clock.BDModeReverse
/-! Opposite incoming legs at the same initial surface. The conserved
Wronskian removes the first inverse-time error from their product. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pulse
open Clock.Bulk.SK.Initial MWZ.Original.Bridge.Past MWZ.Moving
variable {k m s : ℝ} {u du v dv : Wave}
set_option maxHeartbeats 2000000

abbrev Decays (f : Wave) := f =O[atTop] fun t : ℝ => (t^2)⁻¹
def normPair (k : ℝ) : ℂ := I/(2*k)

lemma reflected (hu : Free k (Δ m) u du) (bd : BDData k s u du)
    (hk : 0 < k) (hs : s^2=1) : Decays (Initial.D k s u du) := by
  obtain ⟨C,h⟩ := (reverse_decay hu bd hk hs).bound
  apply IsBigO.of_bound C
  filter_upwards [h] with t ht
  simpa [demod,norm_exp,mul_re] using ht

theorem products (hu : Free k (Δ m) u du) (bu : BDData k s u du)
    (hv : Free k (Δ m) v dv) (bv : BDData k (-s) v dv)
    (hk : 0 < k) (hs : s^2=1)
    (wr : ∀ x : ℝ, x < 0 → du x*v x-dv x*u x = s*(x:ℂ)^2) :
    Decays (fun t => H u t*H v t-normPair k) ∧
    Decays (fun t => H u t*J v dv t-I*k*s*normPair k) := by
  have a : Decays (fun t => Initial.D k s u du t * H v t) := by
    simpa only [mul_one] using (reflected hu bu hk hs).mul (H_bound bv)
  have b : Decays (fun t => H u t * Initial.D k (-s) v dv t) := by
    simpa only [one_mul] using (H_bound bu).mul (reflected hv bv hk ((neg_sq s).trans hs))
  have e : (s:ℂ)^2=1 := by exact_mod_cast hs
  have q (t : ℝ) (ht : 0 < t) : J u du t * H v t - H u t * J v dv t = s := by
    have n := ofReal_ne_zero.mpr ht.ne'
    have w := wr (-t) (by linarith)
    simp only [ofReal_neg,neg_sq] at w
    simp only [Initial.J,H,ofReal_neg]
    field_simp
    linear_combination (t:ℂ) * w
  have n := ofReal_ne_zero.mpr hk.ne'
  constructor
  · apply (a.add b).congr' _ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Initial.D,normPair,ofReal_neg]
    field_simp
    linear_combination (s:ℂ) * q t ht + e + I_sq
  · apply ((a.sub b).const_mul_left (I*k*s)).congr' _ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Initial.D,normPair,ofReal_neg]
    field_simp
    linear_combination q t ht + (J u du t*H v t + H u t*J v dv t) * e + (s:ℂ) * I_sq

end MWZ.Pulse
