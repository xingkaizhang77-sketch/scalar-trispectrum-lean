module
public import MWZ.SwitchingRead
/-! The field-change difference on a BD ray tends to an explicit upper surface. Both switches may vanish identically or follow independent schedules. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

open MWZ.Sector
variable (p : Model) (a : Bool) (w : Cutoffs)
    (h : Allowed θ θ) (hj : 0<mag j) {v : ℝ} (hv : v^2=p.m^2)
variable (E D : ℝ → ℝ) (he : Tendsto E atBot (𝓝[≥] (0:ℝ))) (hd : Tendsto D atBot (𝓝[≥] (0:ℝ)))

include h hj he hd in
theorem terminal_limit (v : ℝ) :
    Tendsto (fun x => surface p a v j (ray (Sector.clip w x) θ) (E x) (D x) w.b)
      atBot (𝓝 (finalValue a p j v 0 w.b (full p j w θ))) := by
  let U := fun x b y =>
    endIntegral (ray (Sector.clip w x) θ) b (mag j) p.m (LogPlane.mix p b (D x) false j y)
  have L : Tendsto U atBot (𝓝 (full p j w θ)) :=
    tendsto_pi_nhds.mpr fun b => tendsto_pi_nhds.mpr fun y => (read_one p w b y h hj D hd).2
  have c : Continuous (fun u : ℝ × (Bool → Bool → ℂ) => finalValue a p j v u.1 w.b u.2) := by
    unfold finalValue factor combine
    fun_prop
  have q := (tendsto_nhdsWithin_iff.mp he).1.prodMk_nhds L
  apply (c.continuousAt.tendsto.comp q).congr'
  filter_upwards with x
  have r : (ray (Sector.clip w x) θ).z a (Sector.clip w x).b = LogPlane.edge (Sector.clip w x).b := by
    simp [Sector.ray,(Sector.clip w x).hb.ne]
  exact (at_end (ray (Sector.clip w x) θ) a p j v (min_le_right _ _) r (E x) (D x)).symm

include h hj hv he hd in
theorem bd_limit :
    Tendsto (fun x => change p a v j (ray (Sector.clip w x) θ) (E x) (D x))
      atBot (𝓝 (finalValue a p j v 0 w.b (full p j w θ))) := by
  have m := remaining p a h hj hv w.b (Sector.clip w) E D
    (Eventually.of_forall (fun _ => rfl)) (Sector.past w) he hd
  simp only [diag] at m
  simpa only [zero_add,sub_add_cancel] using m.add (terminal_limit p a w h hj E D he hd v)

include h hj hv he hd in
theorem independent :
    Tendsto (fun x => change p a v j (ray (Sector.clip w x) θ) (E x) (D x) -
      change p a v j (ray (Sector.clip w x) θ) 0 0) atBot (𝓝 0) := by
  have c : Tendsto (fun _ : ℝ => (0:ℝ)) atBot (𝓝[≥] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,Eventually.of_forall (fun _ => le_rfl)⟩
  simpa using (bd_limit p a w h hj hv E D he hd).sub (bd_limit p a w h hj hv _ _ c c)
end MWZ.Switching
