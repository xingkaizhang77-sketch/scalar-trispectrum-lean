module
public import MWZ.WedgeRate
/-! All tones from the original samples at a moving time endpoint. Only the measured integrals enter the reader. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

variable {K : Mom} (hi : 0<mag (K 0)) (hj : 0<mag (K 1)) (hk : 0<mag (K 2))
    (hl : 0<mag (K 3)) (al : mag (K 0) = mag (K 1)) (hz : K 0+K 1=0) (hp : 0<p.l)
    {a : ℝ} (ha : a<0) (he : 0<e) (he' : e≤1)
    {ρ H : Path} (r : Positive ρ) (v : Below ρ H)
    (c : Controls p (fun d w => remaining w p K hi hj d) ρ)
    (F : ℝ → Cutoffs → ℝ → ℂ)
    (hf : ∀ᶠ h in pos0, ∀ w, F e w h = Join.integral w p K e h)

def test (H : Path) (e a f x : ℝ) :=
  Join.measured p f (F e (W a (-x))) (H a e x)
def recover (H : Path) (e a x : ℝ) :=
  ∑ f ∈ Finset.univ.image (freqAt p), tone f x * limUnder pos0 (test p F H e a f)
def moving (H : Path) (x : ℝ) : Reg :=
  Join.avg (fun d w => (x:ℂ)^(9/2:ℂ) * recover p F H d w.a x)

include hk hl al hz hp ha he he' r v c hf
theorem convergence (i : Join.Labels) :
    Tendsto (test p F H e a (freqAt p i)) pos0
      (𝓝 (group p (coeff p K e (frozen p K a)) (freqAt p i))) := by
  let f := freqAt p i
  let R := fun w => remaining w p K hi hj e
  have t : Tendsto (fun x => readAt p a f R (H a e x,-x)) pos0 (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with x hx using
      (c a e x ha he he' hx _ (v a e x ha he he' hx) i).le
  have m := ((isolate p hi hj hk hl al hz hp ha he he' f (F e) hf).comp
    (tends r v ha he he')).add t
  simp only [Function.comp_apply,R,sub_add_cancel,add_zero] at m
  exact m

theorem restore (x : ℝ) :
    recover p F H e a x = synthesis p (coeff p K e (frozen p K a)) x := by
  unfold recover
  have f (s : ℝ) (hs : s ∈ Finset.univ.image (freqAt p)) :
      tone s x * limUnder pos0 (test p F H e a s) =
      tone s x * group p (coeff p K e (frozen p K a)) s := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    rw [(convergence p hi hj hk hl al hz hp ha he he' r v c F hf i).limUnder_eq]
  rw [Finset.sum_congr rfl f]
  simp only [group,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  have j (i : Join.Labels) : freqAt p i ∈ Finset.univ.image (freqAt p) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp only [Finset.sum_ite_eq,j,ite_true,Fintype.sum_prod_type]
  rfl

end MWZ.Wedge
