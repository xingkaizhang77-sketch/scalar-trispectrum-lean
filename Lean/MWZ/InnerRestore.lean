module
public import MWZ.InnerFilter
/-! Reconstruct only after taking the inner limit for each distinct frequency. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Inner
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded
open MWZ.Spectrum MWZ.Wedge
variable (p : Model) (r : ℝ) {a e : ℝ}

variable {K : Mom} (h0 : 0<mag (K 0)) (h1 : 0<mag (K 1))
    (h2 : 0<mag (K 2)) (h3 : 0<mag (K 3)) (al : mag (K 0)=mag (K 1))
variable (hz : K 0+K 1=0) (hp : 0<p.l) (ha : a<0) (he : 0<e) (he' : e≤1)
  (F : Cutoffs → ℝ → ℂ) (hf : ∀ᶠ h in pos0, ∀ w, F w h = Join.integral w p K e h)
def recover (F : Cutoffs → ℝ → ℂ) (a x : ℝ) :=
  ∑ f ∈ Finset.univ.image (freqAt p), tone f x * limUnder pos0 (fun h => limUnder future (fun b => Strip.adjust f (readAt p a f F) (h,b)))

include h0 h1 h2 h3 al hz hp ha he he' hf
lemma reconstruct (x : ℝ) :
    recover p F a x = synthesis p (Wedge.coeff p K e (frozen p K a)) x := by
  have f (s : ℝ) (hs : s ∈ Finset.univ.image (freqAt p)) :
      tone s x * limUnder pos0 (fun h => limUnder future (fun b => Strip.adjust s (readAt p a s F) (h,b))) =
      tone s x * Wedge.group p (Wedge.coeff p K e (frozen p K a)) s := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    rw [(successive p (freqAt p i) h0 h1 h2 h3 al hz hp ha he he' F hf).limUnder_eq]
  rw [Inner.recover,Finset.sum_congr rfl f]
  simp only [Wedge.group,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  have j (i : Join.Labels) : freqAt p i ∈ Finset.univ.image (freqAt p) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp only [Finset.sum_ite_eq,j,ite_true,Fintype.sum_prod_type]
  rfl

end MWZ.Inner
