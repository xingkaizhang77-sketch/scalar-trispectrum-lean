module
public import MWZ.MeanChart
/-! Integrate a general endpoint against either type of later weight. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Mean
open MWZ.Window MWZ.Window.Split MWZ.Order
variable (w : Cutoffs) (p : Model) {i j : Vec} {h : ℝ} (hh : 0 < h) (hw : w.a ≤ w.b)
    (hi : 0 < mag i) (hj : 0 < mag j) (q : Bool) {n : ℕ}

def dilation (p : Model) (h : ℝ) (q : Bool) := (h:ℂ)^3 * (h:ℂ)^ix (Split.freq p q)
def pull (h : ℝ) (B : Bool → Wave) : Bool → Wave := fun b t => B b (h*t)

lemma translate (r : Fin n) (F G : Weight n) (B : Bool → Wave)
    (u : acceptable (resize w hh) F)
    (v : ∀ b, ContinuousOn (B b) (Icc (h*w.a) (h*w.b)))
    (j : ∀ f : Times n → ℂ, ContinuousOn f (box (resize w hh) n) →
      (∫ t, f t ∂base (window (resize w hh)) n) = (h:ℂ)⁻¹^(3*n) *
        ∫ t, f (stretch h t) ∂base (window w) n)
    (k : ∀ a t, t ∈ box w n → F a (stretch h t) = (h:ℂ)^(3*n+3) *
       (h:ℂ)^ix (Split.freq p q) * G a t) :
    against (resize w hh) F r B = dilation p h q * against w G r (pull h B) := by
  rw [against,against,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have c : ContinuousOn (fun y => F a y * B (a r) (y r)) (box (resize w hh) n) :=
    (u a).mul ((v (a r)).comp (continuous_apply r).continuousOn (fun _ e => e r (mem_univ _)))
  rw [j _ c,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [box_mem w] with t ht
  have g := ofReal_ne_zero.mpr hh.ne'
  rw [k a t ht,pow_add,inv_pow,dilation,pull,show stretch h t r = h*t r from rfl]
  field_simp

include hw hi hj in
lemma via (B : Bool → Wave) (v : ∀ b, ContinuousOn (B b) (Icc (h*w.a) (h*w.b))) (z : Tag) :
    outsideTag (resize w hh) p (up h i) (up h j) q z B =
      dilation p h q * outsideTag w p i j q z (pull h B) := by
  have m {l r : Vec} (hl : 0 < mag l) (hr : 0 < mag r) (y : Bool) :
      against (resize w hh) (Split.mixed p (up h l) (up h r) q y) 0 B =
        dilation p h q * against w (Split.mixed p l r q y) 0 (pull h B) := by
    apply translate w p hh q _ _ _ _ (mix_reg _ p _ _ (pos hh hr) _ _) v (two w hh hw)
    exact fun a t ht => mixed p hh hl hr q y a t
      ((ht 0 (mem_univ _)).2.trans_lt w.hb) ((ht 1 (mem_univ _)).2.trans_lt w.hb)
  rcases z with x|⟨_|_,y⟩
  · unfold outsideTag
    apply translate w p hh q _ _ _ _ (direct_reg _ p _ _ _ _) v (fun f _ => one w hh hw f)
    exact fun a t ht => direct p hh hi hj q x a t ((ht 0 (mem_univ _)).2.trans_lt w.hb)
  · exact m hi hj y
  · exact m hj hi y
end MWZ.Mean
