module
public import MWZ.ReturnCap
/-! Identify the lower real primitive with the early endpoint of the BD integral, for both orientations of the contour and both mixing sources. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}


abbrev Data := Bool → Bool → ℂ

def anchor (p : Model) (j : Vec) (x : ℝ) : Data :=
  fun b u => prim (kernel p j b u) (LogPlane.edge x)

variable (p : Model) (w : Cutoffs) (h : Allowed θ θ) (hj : 0<mag j)
include h hj

theorem arc_vanish (b u : Bool) :
    Tendsto (fun x => prim (kernel p j b u) ((ray w θ).z b x) - anchor p j x b u)
      atBot (𝓝 0) := by
  obtain ⟨C,_,m⟩ := arc_bound p b u hj
  have x : Tendsto (fun x : ℝ => Real.log (-x)) atBot atTop :=
    Real.tendsto_log_atTop.comp tendsto_neg_atBot_atTop
  have z := (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (x.atTop_div_const (by norm_num : (0:ℝ)<2)))).const_mul C
  rw [mul_zero] at z
  apply squeeze_zero_norm' _ z
  filter_upwards [eventually_le_atBot w.b,x.eventually (eventually_ge_atTop 0)] with t ht ht'
  have n := ht.trans_lt w.hb
  have a : 1-w.b/t ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_iff_of_neg n).mpr (by simpa using ht)),
      sub_le_self _ (div_nonneg_of_nonpos w.hb.le n.le)⟩
  have e : (ray w θ).z b t = Ray.onRay b (Real.log (-t)) (θ*(1-w.b/t)) := by
    cases b <;> simp [Sector.ray,LogPlane.edge,dir,Ray.onRay,Ray.point] <;> ring
  rw [e]
  exact m _ _ ht' ⟨mul_nonneg h.pos.le a.1, (mul_le_of_le_one_right h.pos.le a.2).trans h.small⟩

theorem real_past :
    Tendsto (anchor p j) atBot (𝓝 (anchor p j w.b - full p j w θ)) := by
  have c : Tendsto (fun _ : ℝ => (0:ℝ)) atBot (𝓝[≥] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,Eventually.of_forall (fun _ => le_rfl)⟩
  refine tendsto_pi_nhds.mpr fun b => tendsto_pi_nhds.mpr fun u => ?_
  have t := ((read_one p w b u h hj _ c).2.add
    (arc_vanish p w h hj b u)).const_sub (anchor p j w.b b u)
  rw [add_zero] at t
  apply t.congr'
  filter_upwards [eventually_le_atBot w.b] with x hx
  have r : (ray (clip w x) θ).z b (clip w x).b = LogPlane.edge w.b := by
    simp [Sector.ray,clip,w.hb.ne]
  have l : (ray (clip w x) θ).z b (clip w x).a = (ray w θ).z b x := by
    simp only [Sector.ray,clip,min_eq_left hx]
  rw [eval_end _ _ _ _ _ (min_le_right _ _),r,l]
  unfold anchor
  ring

theorem endpoint (w' : Cutoffs) {φ : ℝ} (g : Allowed φ φ) :
    anchor p j w'.b - (anchor p j w.b - full p j w θ) = full p j w' φ := by
  rw [tendsto_nhds_unique (real_past p w h hj) (real_past p w' g hj)]
  exact sub_sub_cancel _ _
end MWZ.Return
