module
public import MWZ.CommonA
public import MWZ.BDOrderANested
/-! The actual ordered complex line at fixed negative closing time.
The turn of both contours is kept in the inner response. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonA
open MWZ.Window MWZ.Spectrum MWZ.External MWZ.ExchangeCharged MWZ.BDOrderBC
open MWZ.BDOrderA.Native (lineFn innerBD extend identify)
open MWZ.LogPlane
variable {p : Model} {P : Bool → Wave} {i j : Vec} {k v b x e : ℝ} {a q : Bool}
set_option maxHeartbeats 750000

def lineB (p : Model) (k : ℝ) (a : Bool) (b : ℝ) :=
  green p k a (soft p k) (gap p k a (soft p k) b)

private def baseLimit (p : Model) (k : ℝ) (a : Bool) (θ : ℝ) :=
  ∀ (b : ℝ) (z : ℂ),
    Tendsto (fun T => BDOrderBC.ordered p k a (soft p k) θ T b z) atBot
      (𝓝 (lineB p k a b z))

private lemma base (p : Model) (hk : 0<k) (a : Bool) {θ : ℝ}
    (u : Tendsto (fun T : ℝ => prim (incoming p k a (soft p k))
        (pt a (Real.log (-T)) θ)) atBot (𝓝 (bd a (incoming p k a (soft p k)))))
    (v : Tendsto (fun T : ℝ => prim (outgoing p k a (!a) (soft p k))
        (pt (!a) (Real.log (-T)) θ)) atBot (𝓝 (bd (!a) (outgoing p k a (!a) (soft p k))))) :
    baseLimit p k a θ := by
  intro b z
  simp_rw [order_shape hk (fun d => soft_lift p d hk) p a]
  exact (((tendsto_const_nhds.sub u).const_mul _).sub_const _).add
    ((tendsto_const_nhds.add v).const_mul _)

theorem ordered_fixed (p : Model) (hk : 0<k) (a : Bool) :
    ∀ᶠ θ in pos0, ∀ (b : ℝ) (z : ℂ),
    Tendsto (fun T => BDOrderBC.ordered p k a (soft p k) θ T b z) atBot
      (𝓝 (lineB p k a b z)) := by
  have v := (small_mode p a hk).density (soft_lift p a hk)
  have w := (other_mode p a hk).density (soft_lift p (!a) hk)
  have m (U : Hol) (d : Bool) (h : Differentiable ℂ (vol U)) (θ : ℝ)
      (j : Tendsto (fun T => contour d U θ T (-1)) atBot
        (𝓝 (BDOrderBC.tail d (vol U) (LogPlane.edge (-1))))) :
      Tendsto (fun T : ℝ => prim (vol U) (pt d (Real.log (-T)) θ)) atBot
        (𝓝 (bd d (vol U))) := by
    simp_rw [contour_eq h,BDOrderBC.tail] at j
    simpa only [sub_sub_cancel] using
      (tendsto_const_nhds (x:=prim (vol U) (LogPlane.edge (-1)))).sub j
  filter_upwards [v.ray (by linarith),w.ray (by linarith)] with θ h i
  exact base p hk a (m _ _ v.grade.time.diff θ (h (-1))) (m _ _ w.grade.time.diff θ (i (-1)))

theorem real_fixed (p : Model) (hk : 0<k) (a : Bool) (b : ℝ) (z : ℂ) :
    Tendsto (fun T => BDOrderBC.ordered p k a (soft p k) 0 T b z) atBot
      (𝓝 (lineB p k a b z)) := by
  have t := (soft_sharp p a hk (small_mode p a hk) (fun _ => rfl)).comp early_log
  have r := (soft_sharp p (!a) hk (other_mode p a hk)
    (fun z => by rw [soft_other];split <;> simp)).comp early_log
  apply base p hk a _ _ b z
  · simp_rw [pt_zero];exact t
  · simp_rw [pt_zero];exact r

lemma line_match (hp : Physical p P) (hj : 0<mag j) (a : Bool) (hb : b<0) :
    pref p * lineB p (mag j) a b (LogPlane.edge b) =
      removed p P a (mag j) b - pref p * CommonBC.miss p (mag j) a b b := by
  apply tendsto_nhds_unique _ (CommonBC.at_b hp hj a le_rfl hb)
  apply ((real_fixed p hj a b (LogPlane.edge b)).const_mul (pref p)).congr'
  filter_upwards [eventually_lt_atBot b] with T hT
  have z := hT.trans hb
  rw [Tilt.sampled,dite_eq_left (show T<0∧b<0 from ⟨z,hb⟩)]
  exact (soft_edge p hj a (⟨T,b,z,hb⟩ : Cutoffs) (t:=b) ⟨hT.le,le_rfl⟩).symm

theorem gap_eq (hp : Physical p P) (hj : 0<mag j) (a : Bool) (hb : b<0) {B : ℂ}
    (h : Lift a 0 (removed p P a (mag j))
      (fun z => pref p * BDOrderBC.green p (mag j) a (soft p (mag j)) B z)) :
    pref p * (B - gap p (mag j) a (soft p (mag j)) b) =
      pref p * CommonBC.tail p (mag j) a b := by
  have d := line_match hp hj a hb
  rw [←h.real b hb,CommonBC.miss,←(small_mode p a hj).real b hb,lineB] at d
  apply mul_left_cancel₀ (BDOrderBC.nonzero p a hj hb)
  unfold BDOrderBC.green at d
  linear_combination -d

theorem fixed_lift (hp : Physical p P) (ha : p.α ≠ 0) (hj : 0<mag j) (a : Bool) (hb : b<0) :
    Lift a 0 (fun x => removed p P a (mag j) x - pref p * CommonBC.miss p (mag j) a b x)
      (fun z => pref p * lineB p (mag j) a b z) := by
  have h := graded hj (fun d => soft_lift p d hj) p a (neg_lt_zero.mpr hj)
    (gap p (mag j) a (soft p (mag j)) b)
  rw [add_neg_cancel,max_self] at h
  refine ⟨h.scale _,fun x hx => ?_⟩
  obtain ⟨B,r,_⟩ := (soft_solved hp ha hj a).solution
  rw [← r.real x hx,CommonBC.miss,←(small_mode p a hj).real x hx,lineB]
  unfold BDOrderBC.green
  linear_combination -small p a (mag j) (LogPlane.edge x)*gap_eq hp hj a hb r

end MWZ.CommonA
