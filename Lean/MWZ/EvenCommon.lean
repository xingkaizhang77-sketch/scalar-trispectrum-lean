module
public import MWZ.EvenBounds
/-! Joint limit for a test mode shared by the branch signs. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Even
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
open MWZ.Wedge
variable {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) {a t : ℝ}
variable {G : Weight n}
def R (a : ℝ) (x : ℝ × ℝ) := back (W a x.2) x.1
def val (ha : a<0) (x : ℝ × ℝ) (s : Bool) :=
  Mean.normalized (W a x.2) p hi hj q ha x.1 s
def test (ha : a<0) (e : ℝ) (G : Weight n) (r : Fin n) (x : ℝ × ℝ) :=
  against (R a x) (Tilt.tilt e G) r (fun _ => val p q hi hj ha x u)

lemma crop_eq (ha : a<0) {x : ℝ × ℝ} (hx : 0<x.1 ∧ x.2<0) :
    box (R a x) n = Tilt.cutAt (n:=n) (a/x.1,x.2) := by
  rw [R,window_eq ha hx.2,back,dite_eq_left hx.1]
  rfl

lemma finite (ha : a<0) (eq : mag i = mag j) {x : ℝ × ℝ} (hx : 0<x.1 ∧ x.2<0)
    (r : Fin n) (g : acceptable (R a x) G) (s : Signs n) :
    Integrable (fun y => G s y * val p q hi hj ha x u (y r))
      (Window.base (window (R a x)) n) := by
  have m : a ≤ x.1 * (R a x).a := by
    rw [R,← start_eq _ hx.1,window_eq ha hx.2]
    exact le_rfl
  have v := Mean.continuous (R a x) p hi hj q u ha eq hx.1 m
  have k : Mean.normalized (R a x) p hi hj q ha x.1 u = val p q hi hj ha x u := by
    funext y
    simp only [R,val,Mean.normalized,past_eq]
  rw [k] at v
  exact on_box ((g s).mul (v.comp (continuous_apply r).continuousOn (fun _ ht => ht r (mem_univ _))))

lemma common (ha : a<0) (eq : mag i = mag j)
    (r : Fin n) (g : ∀ w, acceptable w G)
    (hg : Integrable (Tilt.signed e 0 G r) (Window.base Tilt.allTime n)) :
    Tendsto (test p q u hi hj ha e G r) joint (𝓝 0) := by
  let F := fun x (y : Times n) => (∑ s, Tilt.tilt e G s y) * val p q hi hj ha x u (y r)
  let J := fun x => (box (R a x) n).indicator (F x)
  let ν := Window.base Tilt.allTime n
  have M (x : ℝ × ℝ) (hx : 0<x.1 ∧ x.2<0) := finite p q u hi hj ha eq hx r
    (Common.regular (R a x) e (g _))
  have T : Tendsto (fun x => ∫ y, J x y ∂ν) joint (𝓝 (∫ _, (0:ℂ) ∂ν)) := by
    obtain ⟨C,c,A⟩ := bound p q u hi hj ha
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hg.norm.const_mul C) ?_
    · filter_upwards [start] with x hx
      have m : IntegrableOn (F x) (box (R a x) n) ν := by
        rw [IntegrableOn,show ν = _ from rfl,Tilt.cut_eq]
        simp only [F,Finset.sum_mul]
        exact integrable_finsetSum _ (fun s _ => M x hx s)
      exact (m.integrable_indicator (box_ms _)).aestronglyMeasurable
    · filter_upwards [start,A] with x hx ax
      filter_upwards with y
      by_cases h : y ∈ box (R a x) n
      · have k := (crop_eq (n:=n) ha hx ▸ h : y ∈ Tilt.cutAt (a/x.1,x.2))
        rw [show J x y = F x y from indicator_of_mem h _]
        unfold F
        rw [norm_mul]
        apply (mul_le_mul_of_nonneg_left (ax (y r) (k r (mem_univ _))) (norm_nonneg _)).trans
        simp [Tilt.signed,Tilt.signedEnd,Tilt.tilt,← Finset.sum_mul,Δ,ix,
          Trace.envelope,mul_comm,mul_left_comm,mul_assoc]
      · simp only [J,indicator_of_notMem h,norm_zero]
        positivity
    · filter_upwards [Tilt.support n] with y hy
      have k := (point p q u hi hj ha eq (hy r)).const_mul (∑ s, Tilt.tilt e G s y)
      rw [mul_zero] at k
      refine k.congr' ?_
      filter_upwards [start,(((early ha).comp Wedge.ht).prodMk bt).eventually
        (Tilt.eventually_in y hy)] with x hx h
      exact (indicator_of_mem (show y ∈ box (R a x) n from (crop_eq ha hx).symm ▸ h) (F x)).symm
  simp only [integral_zero] at T
  refine T.congr' ?_
  filter_upwards [start] with x hx
  simp only [J,ν,integral_indicator (box_ms _),Tilt.cut_eq,F,Finset.sum_mul]
  exact integral_finsetSum _ (fun s _ => M x hx s)

end MWZ.Even
