module
public import MWZ.ReturnSlope
/-! Joint upper surface. The inclination may vary in [0,1]. An exactly straight initial endpoint is allowed for the upper surface alone. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}


variable (p : Model) (a : Bool) (hj : 0<mag j) {v : ℝ} (hv : v^2=p.m^2)
variable {ι : Type} {l : Filter ι} {W : ι → Cutoffs} {R : ι → ℝ}
    (hp : Tendsto (fun i => (W i).a) l atBot)
    (ht : Tendsto (fun i => (W i).b) l future)
    (hr : ∀ᶠ i in l, R i ∈ Icc (0:ℝ) 1)

def start (p : Model) (j : Vec) (w : Cutoffs) (θ : ℝ) : Data :=
  fun b u => prim (kernel p j b u) ((ray w θ).z b w.a)

include hp ht in
theorem valid : ∀ᶠ i in l, (W i).a < (W i).b := by
  filter_upwards [hp.eventually (eventually_lt_atBot (-1)),
    ht.eventually (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (-1:ℝ)<0 by norm_num)))]
    with i hi hj
  exact hi.trans (mem_Ioi.mp hj)

include hj hp ht hr in
theorem move :
    Tendsto (fun i => start p j (W i) (R i) - anchor p j (W i).a) l (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun b => tendsto_pi_nhds.mpr fun u => ?_
  obtain ⟨C,_,m⟩ := arc_bound p b u hj
  have x : Tendsto (fun i => Real.log (-(W i).a)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_neg_atBot_atTop.comp hp)
  have z := (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (x.atTop_div_const (by norm_num : (0:ℝ)<2)))).const_mul C
  rw [mul_zero] at z
  apply squeeze_zero_norm' _ z
  filter_upwards [valid hp ht,hr,x.eventually (eventually_ge_atTop 0)] with i hi hx he
  let B := W i
  have r : 1-B.b/B.a ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_iff_of_neg B.ha).mpr (by simpa using hi.le)),
      sub_le_self _ (div_nonneg_of_nonpos B.hb.le B.ha.le)⟩
  have e : (ray B (R i)).z b B.a = Ray.onRay b (Real.log (-B.a)) (R i*(1-B.b/B.a)) := by
    cases b <;> simp [Sector.ray,LogPlane.edge,dir,Ray.onRay,Ray.point] <;> ring
  change ‖prim (kernel p j b u) ((ray B (R i)).z b B.a) - anchor p j B.a b u‖ ≤ _
  rw [e]
  exact m _ _ he ⟨mul_nonneg hx.1 r.1,(mul_le_of_le_one_right hx.1 r.2).trans hx.2⟩

include hj hv hp ht hr in
theorem upper (hl : 0<p.l) :
    Tendsto (fun i => Fields.scaleF p a * surface p a v j (ray (W i) (R i)) 0 0 (W i).b -
      Branch.subterm p j false a v (W i)) l (𝓝 (Fields.extra p (mag j) a v)) := by
  let B : Cutoffs := Split.restrictTo (-1) (-1) (by norm_num) (by norm_num)
  have h := Pure.allowed (by norm_num : (0:ℝ)<1) le_rfl
  have z := (move p hj hp ht hr).add ((real_past p B h hj).comp hp)
  simp only [Function.comp_apply,sub_add_cancel,zero_add] at z
  apply (diagonal p a hj hv hl h B ht z).congr'
  filter_upwards [valid hp ht] with i hi
  let w := W i
  let g := ray w (R i)
  have r (b : Bool) : g.z b w.b = LogPlane.edge w.b := by simp [g,Sector.ray,w.hb.ne]
  rw [at_end g a p j v hi.le (r a),row,pole,← Fields.counter p hv]
  congr 2
  apply congrArg (finalValue a p j v 0 w.b)
  funext b y
  rw [eval_end p j b y g hi.le,r]
  rfl
end MWZ.Return
