module
public import MWZ.MeanScaling
/-! The small term integrated against all later physical vertices. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Mean
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.FiniteCollapsed
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j)
    (q : Bool) {n : ℕ} {G : Weight n} {a t h : ℝ}

lemma test_int (ha : a < 0) (e : mag i = mag j) (hh : 0<h) (hw : a ≤ h*w.a)
    (r : Fin n) (hf : acceptable w G) (u : Signs n) :
    Integrable (fun y => G u y * normalized w p hi hj q ha h (u r) (y r)) (base (window w) n) :=
  on_box ((hf u).mul ((continuous w p hi hj q (u r) ha e hh hw).comp
    (continuous_apply r).continuousOn (fun _ ht => ht r (mem_univ _))))

lemma test (ha : a < 0) (e : mag i = mag j) (r : Fin n) (hf : acceptable w G) (u : Signs n) :
    Tendsto (fun h => ∫ y, G u y * normalized w p hi hj q ha h (u r) (y r) ∂base (window w) n)
      (𝓝[>] 0) (𝓝 0) := by
  have v := on_box ((hf u).mul ((power w (3/2)).comp
      (continuous_apply r).continuousOn (fun _ ht => ht r (mem_univ _))))
  have g : (0:ℂ) = ∫ _y, (0:ℂ) ∂base (window w) n := by simp
  conv_rhs => rw [g]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ v.norm ?_
  · filter_upwards [self_mem_nhdsWithin,(towards w.ha).eventually (Ioo_mem_nhdsLT ha)] with h hh hl
    exact (test_int w p hi hj q ha e hh hl.1.le r hf u).aestronglyMeasurable
  · filter_upwards [majorize w p hi hj q (u r) ha e] with h h1
    filter_upwards [box_mem w] with y hy
    simp only [Pi.mul_apply,Function.comp_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left (h1 (y r) (hy r (mem_univ _))) (norm_nonneg _)
  · filter_upwards [box_mem w] with y hy
    have ht := (hy r (mem_univ _)).2.trans_lt w.hb
    simpa using (point w p hi hj q (u r) ha e ht).const_mul (G u y)

lemma zero (ha : a < 0) (e : mag i = mag j) (r : Fin n) (hf : acceptable w G) :
    Tendsto (fun h => against w G r (normalized w p hi hj q ha h)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [against,Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun u _ => test w p hi hj q ha e r hf u)

def plain (k : ℝ) : Bool → Wave := fun _ => Trace.directPhase p q k
def zoom (ha : a < 0) (h : ℝ) : Bool → Wave := fun b t =>
  Trace.directPhase p q (mag j) (h*t) + Trace.smallPart p hi hj q b ha (h*t,h*w.b)

lemma separate (ha : a < 0) (e : mag i = mag j) (hh : 0<h) (hw : a ≤ h*w.a)
    (r : Fin n) (hf : acceptable w G) :
    against w G r (zoom w p hi hj q ha h) =
      (h:ℂ)^(ix (Split.freq p q)) * against w G r (plain p q (mag j)) +
      (h:ℂ)^(3/2:ℂ) * against w G r (normalized w p hi hj q ha h) := by
  simp only [against,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have c : ContinuousOn (plain p q (mag j) (u r)) (Icc w.a w.b) := by
    unfold plain Trace.directPhase
    exact (power w _).const_mul _
  have l : Integrable (fun t => G u t * plain p q (mag j) (u r) (t r)) (base (window w) n) := on_box ((hf u).mul (c.comp (continuous_apply r).continuousOn
    (fun _ ht => ht r (mem_univ _))))
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (l.const_mul _) ((test_int w p hi hj q ha e hh hw r hf u).const_mul _)]
  apply integral_congr_ae
  filter_upwards [box_mem w] with y hy
  have hn : (h:ℂ)^(3/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hh.ne'))
  simp only [zoom,Trace.directPhase,plain,normalized,expand _ hh ((hy r (mem_univ _)).2.trans_lt w.hb),
    Fintype.sum_bool]
  field_simp
end MWZ.Mean
