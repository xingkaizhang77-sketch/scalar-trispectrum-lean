module
public import MWZ.StripFilter
/-! Reconstruct from the two-parameter limit. No relation between the rates of h and b is imposed. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Strip
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded
open MWZ.Spectrum MWZ.Wedge
variable (p : Model) (r : ℝ) {a e : ℝ}

variable {K : Mom} (h0 : 0<mag (K 0)) (h1 : 0<mag (K 1))
    (h2 : 0<mag (K 2)) (h3 : 0<mag (K 3)) (al : mag (K 0)=mag (K 1))
variable (hz : K 0+K 1=0) (hp : 0<p.l) (ha : a<0) (he : 0<e) (he' : e≤1)
  (F : Cutoffs → ℝ → ℂ) (hf : ∀ᶠ h in pos0, ∀ w, F w h = Join.integral w p K e h)
def recover (F : Cutoffs → ℝ → ℂ) (a x : ℝ) :=
  ∑ f ∈ Finset.univ.image (freqAt p), tone f x * limUnder joint (adjust f (readAt p a f F))

include h0 h1 h2 h3 al hz hp ha he he' hf
lemma reconstruct (x : ℝ) :
    recover p F a x = synthesis p (Wedge.coeff p K e (frozen p K a)) x := by
  have f (s : ℝ) (hs : s ∈ Finset.univ.image (freqAt p)) :
      tone s x * limUnder joint (adjust s (readAt p a s F)) =
      tone s x * Wedge.group p (Wedge.coeff p K e (frozen p K a)) s := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    rw [(joint_limit p (freqAt p i) h0 h1 h2 h3 al hz hp ha he he' F hf).limUnder_eq]
  rw [Strip.recover,Finset.sum_congr rfl f]
  simp only [Wedge.group,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  have j (i : Join.Labels) : freqAt p i ∈ Finset.univ.image (freqAt p) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp only [Finset.sum_ite_eq,j,ite_true,Fintype.sum_prod_type]
  rfl

theorem nested (G : ℝ → ℂ) (exists_b : ∀ᶠ h in pos0,
    Tendsto (fun b => adjust r (readAt p a r F) (h,b)) future (𝓝 (G h))) :
    Tendsto G pos0 (𝓝 (Wedge.group p (Wedge.coeff p K e (frozen p K a)) r)) :=
  Wedge.iterated (joint_limit p r h0 h1 h2 h3 al hz hp ha he he' F hf) exists_b

theorem original (G : ℝ → ℂ) (exists_b : ∀ᶠ h in pos0,
    Tendsto (fun b => readAt p a r F (h,b)) future (𝓝 (G h))) {z : ℂ}
    (final_h : Tendsto G pos0 (𝓝 z)) :
    z = Wedge.group p (Wedge.coeff p K e (frozen p K a)) r := by
  let A := fun h => (tone r 4 * G (4*h) - 8*G h)/(tone r 4-8)
  have v := Spectrum.shrink (by norm_num : (0:ℝ)<4)
  have q : Tendsto A pos0 (𝓝 z) := by
    have n : tone r 4 - 8 ≠ 0 := by
      intro t
      have b := Join.modulus r (by norm_num : (0:ℝ)<4)
      rw [sub_eq_zero.mp t] at b
      norm_num at b
    have d := (((final_h.comp v).const_mul (tone r 4)).sub (final_h.const_mul 8)).div_const
      (tone r 4-8)
    rw [← sub_mul,mul_div_cancel_left₀ _ n] at d
    exact d
  apply tendsto_nhds_unique q
  apply nested p r h0 h1 h2 h3 al hz hp ha he he' F hf
  filter_upwards [exists_b,v.eventually exists_b] with h h1 h2
  exact ((h2.const_mul (tone r 4)).sub (h1.const_mul 8)).div_const _
end MWZ.Strip
