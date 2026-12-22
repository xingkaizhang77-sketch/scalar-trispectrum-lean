module
public import MWZ.RimTail
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late
open MWZ.Probe MWZ.Pure MWZ.LogPlane MWZ.Moving MWZ.Spectrum
variable {θ k r h x s l e a d : ℝ} {w W : Cutoffs} (ht : Allowed θ θ) (p : Model)
    (hk : 0<k) (hr : 0<r)

open MWZ.Moment (diff diff_sub diff_mul diff_add diff_div)
def takeSix (p : Model) (z : Bool) (f : ℝ → ℂ) (t : ℝ) :=
  (samples p.m t f + (if z then -1 else 1)*samples p.m (shift p.m t) f)/2
def cost (p : Model) :=
  (1+‖(Probe.gain p.m:ℂ)^2+(Probe.gain p.m:ℂ)^4‖+‖(Probe.gain p.m:ℂ)^6‖) / ‖Probe.den p.m‖

lemma cost_nn : 0≤cost p := by unfold cost;positivity
lemma three {f : ℝ → ℂ} {A : ℝ} (hs : ∀ᶠ t in pos0, ‖f t‖≤A) :
    ∀ᶠ t in pos0, ‖samples p.m t f‖≤cost p * A := by
  have T : Tendsto (period p.m) pos0 pos0 := (Probe.scale p.m).comp (Probe.scale p.m)
  filter_upwards [hs,T.eventually hs,(T.comp T).eventually hs] with t a b c
  simp only [samples,cost,norm_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  conv_rhs => rw [add_mul,add_mul,one_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_left a (norm_nonneg _))
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact add_le_add c (mul_le_mul_of_nonneg_left b (norm_nonneg _))

lemma six {f : ℝ → ℂ} {A : ℝ} (z : Bool) (hs : ∀ᶠ t in pos0, ‖f t‖≤A) :
    ∀ᶠ t in pos0, ‖takeSix p z f t‖≤cost p * A := by
  have u := three p hs
  filter_upwards [u,(Probe.scale p.m).eventually u] with t a b
  rw [takeSix,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_two]
  apply (norm_add_le _ _).trans
  rw [norm_mul,show ‖(if z then -1 else 1:ℂ)‖=1 by split <;>simp,one_mul]
  exact add_le_add a b

lemma linear (z : Bool) (n : ℕ) (F : ℝ → ℝ → ℂ) :
    diff d (fun y => takeSix p z (fun t => F t y) s) n a =
      takeSix p z (fun t => diff d (F t) n a) s := by
  simp only [takeSix,samples,diff_div,diff_add,diff_sub,diff_mul]

lemma linear_sub (z : Bool) (f g : ℝ → ℂ) :
    takeSix p z f s - takeSix p z g s = takeSix p z (fun t => f t-g t) s := by
  unfold takeSix samples;ring

end MWZ.Rim
