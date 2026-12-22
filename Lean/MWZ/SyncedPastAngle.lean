module
public import MWZ.SyncedPastSame
/-! Place the initial points of the entire A graph at exactly the same
opening angle as the auxiliary hard arms, even at finite cutoffs.
The new restricted-path version of dominated convergence uses the
unmodified costs, time-ordering and graph bounds of RayDCT and RayTrees. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.SyncedPast
namespace Exact
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure
set_option maxHeartbeats 1300000

def back (w : Cutoffs) : ℝ := min w.a (w.a * (w.a-w.b)/(w.a-6*w.b))
def wide (w : Cutoffs) := clip w (back w)
lemma inside (w : Cutoffs) : Icc w.a w.b ⊆ Icc (wide w).a (wide w).b :=
  Icc_subset_Icc ((min_le_left _ _).trans (min_le_left _ _)) le_rfl
def piece (w : Cutoffs) (θ φ : ℝ) : Path w where
  z := (curve (wide w) θ φ).z
  d := (curve (wide w) θ φ).d
  der i t ht := (curve (wide w) θ φ).der i t (inside w ht)
  cont i := ((curve (wide w) θ φ).cont i).mono (inside w)

lemma back_limit (w : Cutoffs) : Tendsto (fun x => back (clip w x)) atBot atBot :=
  tendsto_atBot.2 fun y => (eventually_le_atBot y).mono fun _ h =>
    (min_le_left _ _).trans ((min_le_left _ _).trans h)

lemma endpoints_exact (w : Cutoffs) (h : w.a<6*w.b) (θ : ℝ) :
    sameEnds (piece w (6/5*θ) θ) (BDOrderBC.sloped w θ) := by
  have hb := w.hb
  have ht : w.a<w.b := by linarith
  have hd : w.a-6*w.b<0 := by linarith
  have e : w.a*(w.a-w.b)/(w.a-6*w.b) ≤ w.a := by
    rw [div_le_iff_of_neg hd]
    nlinarith [mul_pos_of_neg_of_neg w.ha hb]
  have f : (wide w).a = w.a*(w.a-w.b)/(w.a-6*w.b) := by
    simp only [wide,clip,back,min_eq_right e,min_eq_left (e.trans ht.le)]
  have j : tilt (wide w) (6/5*θ) θ w.a = θ := by
    rw [tilt,f,show (wide w).b = w.b by rfl]
    field_simp [w.ha.ne,hd.ne,(sub_neg.mpr ht).ne]
    ring
  have k : tilt (wide w) (6/5*θ) θ w.b = 0 := by
    simp [tilt,wide,clip,w.hb.ne]
  intro a
  rw [LogPlane.endpoints,LogPlane.endpoints,BDOrderBC.startPoint ht,BDOrderBC.endPoint]
  change ((curve (wide w) (6/5*θ) θ).z a w.a,(curve (wide w) (6/5*θ) θ).z a w.b) = _
  rw [coordinates,coordinates,j,k]
  exact Prod.ext rfl (BDOrderBC.pt_zero a _)

variable {n : ℕ} (w : Cutoffs)
def Restricted (θ φ : ℝ) (F : Body n) : Prop :=
  Integrable (F (ray w θ)) (base (Span.past w.b) n) ∧
    Tendsto (fun x => ∫ y, F (piece (clip w x) θ φ) y ∂base (window (clip w x)) n)
      atBot (𝓝 (∫ y, F (ray w θ) y ∂base (Span.past w.b) n))

theorem cutLift (θ φ : ℝ) (F : Body n)
    (hc : ∀ {u : Cutoffs} (g : Path u), ContinuousOn (F g) (box u n))
    (hp : ∀ (y : Times n), Tendsto (fun x => F (curve (clip w x) θ φ) y) atBot
      (𝓝 (F (ray w θ) y)))
    (hs : ∀ u, F (piece u θ φ) = F (curve (wide u) θ φ))
    {C : ℝ} (hC : 0≤C)
    (hb : ∀ (u : Cutoffs), u.b = w.b → ∀ (y : Times n), y ∈ box u n →
      ‖F (curve u θ φ) y‖ ≤ C) : Restricted w θ φ F := by
  have := Span.total w.hb
  let μ := base (Span.past w.b) n
  let A (x : ℝ) := (box (clip w x) n).indicator (F (piece (clip w x) θ φ))
  have m (x : ℝ) : AEStronglyMeasurable (A x) μ := by
    have h := on_box (hc (piece (clip w x) θ φ))
    rw [← Span.cut] at h
    exact (IntegrableOn.integrable_indicator h (Span.box_ms _)).aestronglyMeasurable
  have l : ∀ᵐ y ∂μ, Tendsto (fun x => A x y) atBot (𝓝 (F (ray w θ) y)) := by
    filter_upwards [Span.supp (n:=n) w.b w.hb] with y hy
    apply ((hp y).comp (back_limit w)).congr'
    filter_upwards [eventually_all.mpr (fun i : Fin n => eventually_le_atBot (y i))] with x hx
    have h : y ∈ box (clip w x) n := fun i _ =>
      ⟨(min_le_left _ _).trans (hx i),hy i (mem_univ i)⟩
    unfold A
    rw [indicator_of_mem h,hs]
    rfl
  have bound (x : ℝ) (y : Times n) : ‖A x y‖ ≤ C := by
    unfold A
    by_cases h : y ∈ box (clip w x) n
    · rw [indicator_of_mem h]
      rw [hs]
      exact hb (wide (clip w x)) rfl y (fun i hi => inside _ (h i hi))
    · rw [indicator_of_notMem h,norm_zero]
      exact hC
  have i : Integrable (fun _ : Times n => C) μ := integrable_const _
  constructor
  · apply i.mono' (aestronglyMeasurable_of_tendsto_ae atBot m l)
    filter_upwards [l] with y hy
    exact le_of_tendsto hy.norm (Eventually.of_forall fun x => bound x y)
  · have t := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall m)
      (Eventually.of_forall fun x => Eventually.of_forall (bound x)) i l
    apply t.congr'
    filter_upwards with x
    unfold A
    rw [integral_indicator (Span.box_ms _)]
    change (∫ y, F _ y ∂(base (Span.past (clip w x).b) n).restrict (box (clip w x) n)) = _
    rw [Span.cut]

end Exact
end MWZ.SyncedPast
