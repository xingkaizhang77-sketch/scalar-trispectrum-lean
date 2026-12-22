module
public import MWZ.OrdersRule
public import MWZ.GeneralMoment
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum

structure Control (f : Wave) : Prop where
  reg : ContinuousOn f (Ioi 0)
  shifted : ∀ e : ℝ, 0<e →
    IntegrableOn (fun x : ℝ => (x:ℂ)^2 * (damping e x * f x)) (Ioi 0)

namespace Control
variable {f g : Wave}
lemma add (h : Control f) (j : Control g) : Control (fun x => f x + g x) := by
  refine ⟨h.reg.add j.reg,fun e he => ?_⟩
  simpa only [mul_add,Pi.add_def] using (h.shifted e he).add (j.shifted e he)
lemma scale (h : Control f) (c : ℂ) : Control (fun x => c * f x) := by
  refine ⟨continuousOn_const.mul h.reg,fun e he => ?_⟩
  apply ((h.shifted e he).const_mul c).congr
  exact .of_forall fun x => by dsimp;ring
lemma moment {z j : ℂ} (hz : -2<z.re) (hj : j.re=0) : Control (InIn.M z j) := by
  refine ⟨Mcont z j,fun e he => ?_⟩
  have b : 0<(j+e).re := by simp [hj,he]
  have i := Mint (a:=z+2) (by simp;linarith) b
  have r := Mint (a:=z+2+1) (by simp;linarith) b
  apply (i.add (r.const_mul (e:ℂ))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change InIn.M (z+2) (j+e) x + e*InIn.M (z+2+1) (j+e) x = _
  rw [succM _ _ x hx,show z+2=z+1+1 by ring,succM _ _ x hx,succM _ _ x hx]
  simp only [InIn.M,damping,add_mul,neg_add,exp_add]
  ring

lemma congr (h : Control f) (eq : EqOn g f (Ioi 0)) : Control g := by
  refine ⟨h.reg.congr eq,fun e he => ?_⟩
  apply (h.shifted e he).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using by simp [eq hx]

lemma vertex (w : ℝ) {j : ℂ} (hj : j.re=0) :
    Control (InIn.vertex w (fun t => 1+t) j) := by
  apply ((moment (z:=s w) (by norm_num [s,ix]) hj).add
    ((moment (z:=s w+1) (by norm_num [s,ix]) hj).scale j)).congr
  intro x hx
  dsimp only
  rw [InIn.vertex,succM _ _ x hx];ring

lemma cont (h : Control f) (e : ℝ) :
    ContinuousOn (fun x => damping e x * f x) (Ioi 0) :=
  (show Continuous (damping e) by unfold damping; fun_prop).continuousOn.mul h.reg

lemma remote (h : Control f) {e : ℝ} (he : 0<e) :
    IntegrableOn (fun x => damping e x * f x) (Ioi 1) := by
  have a := Ioi_subset_Ioi (zero_le_one' ℝ)
  apply ((h.shifted e he).mono_set a).norm.mono'
    (((h.cont e).mono a).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul (a:=(x:ℂ)^2),norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos (a hx)]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (mem_Ioi.mp hx).le)

lemma localGap (h : Control f) :
    IntegrableOn (fun x => damping 1 x * f x - damping 2 x * f x) (Ioo 0 1) := by
  have a : Ioo (0:ℝ) 1 ⊆ Ioi 0 := Ioo_subset_Ioi_self
  apply (((h.shifted 1 one_pos).mono_set a).norm.const_mul (5*Real.exp 1)).mono'
    ((((h.cont 1).sub (h.cont 2)).mono a).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have k := low zero_le_one le_rfl hx.1.le
  have u := low zero_le_one le_rfl (by linarith [hx.1] : 0 ≤ 2*x)
  rw [show D 1 (2*x)=D 2 x by simp [D]] at u
  have j : |D 1 x-D 2 x| ≤ 5*x^2 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have y : 1 ≤ Real.exp 1*|D 1 x| := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le)
    rw [D,one_mul,← mul_assoc,← Real.exp_add]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by linarith [hx.2])) (by linarith [hx.1])
  simp only [Pi.sub_apply]
  rw [←sub_mul,norm_mul,norm_mul,norm_mul (damping 1 x),norm_pow,norm_real,Real.norm_eq_abs,
    abs_of_pos hx.1,D_eq,D_eq,←ofReal_sub,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  calc
    _ ≤ 5*x^2 * ‖f x‖ := mul_le_mul_of_nonneg_right j (norm_nonneg _)
    _ ≤ 5*x^2 * ‖f x‖ * (Real.exp 1 * |D 1 x|) := le_mul_of_one_le_right (by positivity) y
    _ = _ := by ring

lemma test (h : Control f) : Test (fun e t => damping e (-t)*f (-t)) := by
  refine ⟨fun e t _ => by simp [damping],fun e _ T r ht hr => ?_,?_⟩
  · exact (((h.cont e).comp continuous_neg.continuousOn
       (fun _ k => neg_pos.mpr (negInterval ht hr k)))).intervalIntegrable
  have b := h.localGap.comp_neg
  simpa using b

end Control
end MWZ.Orders
