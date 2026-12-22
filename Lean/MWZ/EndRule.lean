module
public import MWZ.EndMean
/-! Move the two-vertex part only. The response of the remaining
one-vertex terms and the endpoint subtractions is fixed by their own
finite-part prescription, before their values are known. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Branch
open MWZ.Spectrum
abbrev Test := Cutoffs → ℂ

def Transfer (F : Test) (P : ℝ → ℂ) : Prop :=
  SK.Regular F ∧ ∃ J G : ℝ → ℂ,
    (∀ t, 0<t → Tendsto (observation F t⁻¹) pos0 (𝓝 (G t))) ∧
    ContinuousOn G (Ioi 0) ∧
    (∀ t, 0<t → HasDerivAt J (G t) t) ∧
    Tendsto (fun t => P t - J t / t) atTop (𝓝 0)

variable {F H : Test} {P Q : ℝ → ℂ} {z : ℂ}
theorem reg_add (a : SK.Regular F) (b : SK.Regular H) : SK.Regular (F+H) := by
  intro e x he hx h
  have u (t : ℝ) : sampleAt (F+H) x t = sampleAt F x t + sampleAt H x t := by
    unfold sampleAt;split <;> simp
  simp only [u,mul_add]
  exact (a e x he hx h).add (b e x he hx h)

lemma Transfer.add (a : Transfer F P) (b : Transfer H Q) : Transfer (F+H) (P+Q) := by
  obtain ⟨r,J,G,u,c,h,k⟩ := a
  obtain ⟨s,L,U,v,d,i,m⟩ := b
  refine ⟨reg_add r s,J+L,G+U,?_,c.add d,fun t ht => (h t ht).add (i t ht),?_⟩
  · intro t ht
    apply ((u t ht).add (v t ht)).congr'
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0:ℝ)<1)] with x hx
    exact (Shared.add_eval r s (inv_pos.mpr ht) hx.1 hx.2).symm
  · have g := k.add m
    rw [zero_add] at g
    exact g.congr (fun _ => by simp only [Pi.add_apply,add_div];abel)

lemma isolate (b : SK.Regular (H+F)) (a : SK.Regular F)
    {G : ℝ → ℂ} (g : ∀ t : ℝ, 0<t → Tendsto (observation F t⁻¹) pos0 (𝓝 (G t)))
    {t : ℝ} (ht : 0<t)
    (v : Tendsto (observation (H+F) t⁻¹) pos0 (𝓝 z)) :
    Tendsto (observation H t⁻¹) pos0 (𝓝 (z - G t)) := by
  have n : SK.Regular ((-1:ℂ) • F) := by
    intro e x he hx hs
    have u (s : ℝ) : sampleAt ((-1:ℂ) • F) x s = -1 * sampleAt F x s := by
      unfold sampleAt;split <;> simp
    simp only [u,mul_left_comm (weightAt e _) (-1:ℂ)]
    exact (a e x he hx hs).const_mul _
  apply (v.sub (g t ht)).congr'
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0:ℝ)<1)] with x hx
  rw [← show H+F+(-1:ℂ) • F=H by simp,Shared.add_eval b n (inv_pos.mpr ht) hx.1 hx.2,
    Shared.mul_eval]
  simp [sub_eq_add_neg]

lemma close_sub (r : Reads (H+F) z) (a : SK.Regular F)
    {G : ℝ → ℂ} (g : ∀ t : ℝ, 0<t → Tendsto (observation F t⁻¹) pos0 (𝓝 (G t)))
    {t : ℝ} (ht : 0<t) :
    Tendsto (observation H t⁻¹) pos0 (𝓝 (close (H+F) t - G t)) := by
  obtain ⟨b,L,k,_⟩ := r
  have v := k _ (inv_pos.mpr ht)
  rw [close,ite_eq_left ht,v.limUnder_eq]
  exact isolate b a g ht v

theorem transfer (r : Reads (H+F) z) (p : Transfer F P) :
    ∀ᶠ A in atTop, Tendsto (fun t => mean A (close H) t + P t) atTop (𝓝 z) := by
  obtain ⟨s,J,G,g,c,d,h⟩ := p
  have u := close_limit r
  filter_upwards [tail_int (close_meas r) u] with A hA
  have k := (mean_limit u hA.1 hA.2).add h
  have q : Tendsto (fun t : ℝ => J A / (t:ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,div_eq_mul_inv,ofReal_inv,ofReal_zero,mul_zero] using
      (continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero (𝕜:=ℝ))).const_mul (J A)
  have w := k.add q
  rw [add_zero,add_zero] at w
  apply w.congr'
  filter_upwards [eventually_ge_atTop A] with t ht
  have m (x : ℝ) (hx : x ∈ uIcc A t) : 0<x := by
    rw [uIcc_of_le ht] at hx
    exact hA.1.trans_le hx.1
  have i := (c.mono (show uIcc A t ⊆ Ioi 0 from fun _ hx => m _ hx)).intervalIntegrable (μ:=volume)
  have y : (∫ x in A..t, close H x) = ∫ x in A..t, (close (H+F) x - G x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [close,ite_eq_left (m _ hx),(close_sub r s g (m _ hx)).limUnder_eq]
  rw [mean,mean,y,intervalIntegral.integral_sub (hA.2 A t le_rfl ht) i,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => d x (m x hx)) i]
  simp only [sub_div]
  abel
end MWZ.Branch
