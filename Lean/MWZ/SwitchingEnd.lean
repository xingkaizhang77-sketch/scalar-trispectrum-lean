module
public import MWZ.SwitchingPast
/-! The entire lower surface vanishes on the tilted BD contour, even with both switches off. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

variable (p : Model) (a : Bool) (v : ℝ) (h : Allowed θ φ) (hj : 0<mag j)
include h hj in
theorem early_estimate (B : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (w : Cutoffs), w.b=B → w.a≤2*w.b → ∀ e∈Icc (0:ℝ) 1, ∀ d : ℝ, 0≤d →
      ‖surface p a v j (curve w θ φ) e d w.a‖ ≤
        C * Real.exp (growth θ j/2*(B-w.a)) := by
  have hm : p.m≠0 := (Action.mu_pos p.principal).ne'
  obtain ⟨A,n,u⟩ := Ray.uniform hm
  have f := factor_grade h a B v
  have k := liftG (Pure.lamp (b:=B) h a j false hj)
  have g := wave_bound h p hj n (u hj) a B
  have x := liftG (power_grade (B:=B) h a (z:=-ix p.l) (by simp [ix]))
  have q := ((liftG (Grade.fixed B (Δ v))).left g).add
    ((liftG (Grade.fixed B (-1))).left (past_wave h p hj a B))
  have r := ((liftG (Grade.fixed B (2*I*p.Λ))).left k).mul q
  have s := ((liftG (Grade.fixed B (p.BG*(Δ v+ix p.l)))).left x).left
    ((k.mul k).weaken (rates h hj).2)
  obtain ⟨C,c,t⟩ := (f.left (r.add s)) (-(growth θ j)/2) (by linarith [(rates h hj).1])
  refine ⟨C,c,fun w hw l e he d hd => ?_⟩
  have m := t w hw w.a ⟨le_rfl,by linarith [w.hb]⟩ e he d hd
  simpa only [surface,boundary,Fields.P,pastOnly,Pure.entry,l,and_self,ite_true,
    neg_one_mul,← sub_eq_add_neg,← pow_two,show Pure.energy θ (mag j)+mag j/2*θ + -(growth θ j)/2 =
      growth θ j/2 by unfold growth;ring] using! m

include h hj in
theorem no_initial {ι : Type*} {l : Filter ι} (B : ℝ) (W : ι → Cutoffs) (E D : ι → ℝ)
    (hB : ∀ᶠ i in l, (W i).b=B) (hW : Tendsto (fun i => (W i).a) l atBot)
    (hE : ∀ᶠ i in l, E i ∈ Icc (0:ℝ) 1) (hD : ∀ᶠ i in l, 0≤D i) :
    Tendsto (fun i => surface p a v j (curve (W i) θ φ) (E i) (D i) (W i).a) l (𝓝 0) := by
  obtain ⟨C,_,m⟩ := early_estimate p a v h hj B
  have q : Tendsto (fun i => growth θ j/2*(B-(W i).a)) l atBot := by
    apply tendsto_atBot.2
    intro t
    have r : growth θ j/2<0 := by linarith [(rates h hj).1]
    filter_upwards [hW.eventually (eventually_le_atBot (B-t/(growth θ j/2)))] with i hi
    rw [mul_comm,← div_le_iff_of_neg r]
    linarith
  apply squeeze_zero_norm' _ (by simpa using (Real.tendsto_exp_atBot.comp q).const_mul C :
    Tendsto (fun i => C * Real.exp (growth θ j/2*(B-(W i).a))) l (𝓝 0))
  filter_upwards [hB,hW.eventually (eventually_le_atBot (2*B)),hE,hD] with i hb ht he hd
  exact m (W i) hb (by rwa [hb]) _ he _ hd

variable {v : ℝ} (hv : v^2=p.m^2)
include h hj hv in
theorem remaining {ι : Type*} {l : Filter ι} (B : ℝ) (W : ι → Cutoffs) (E D : ι → ℝ)
    (hB : ∀ᶠ i in l, (W i).b=B) (hW : Tendsto (fun i => (W i).a) l atBot)
    (hE : Tendsto E l (𝓝[≥] (0:ℝ))) (hD : Tendsto D l (𝓝[≥] (0:ℝ))) :
    Tendsto (fun i => change p a v j (curve (W i) θ φ) (E i) (D i) -
      surface p a v j (curve (W i) θ φ) (E i) (D i) B) l (𝓝 0) := by
  have x := tendsto_nhdsWithin_iff.mp hE
  have y := tendsto_nhdsWithin_iff.mp hD
  have u := no_initial p a v h hj B W E D hB hW
    (x.2.and (x.1.eventually (ge_mem_nhds zero_lt_one))) y.2
  have m := remove p a hj hv h B W E D
    (by filter_upwards [hB,hW.eventually (eventually_le_atBot B)] with i hb hi;exact ⟨hb,hb.symm ▸ hi⟩)
    hE hD
  have t := m.sub u
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards [hB] with i hi
  simp only [defect,hi]
  ring
end MWZ.Switching
