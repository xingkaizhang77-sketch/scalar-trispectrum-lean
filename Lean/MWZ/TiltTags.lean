module
public import MWZ.TiltArm
/-! Put the two independent vertex factors into the actual mixed
propagator integrals. Keep both placements, both mixings and both powers. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Tilt
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.Spectrum MWZ.FiniteCollapsed
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j)
    (q : Bool) {n : ℕ} {e h : ℝ}

def arm (i j : Vec) (e : ℝ) (k l : Vec) : Tag → ℝ → ℂ
  | .inl x => ordered w p q i j e
      (fun h => Split.direct p (Mean.up h k) (Mean.up h l) (!q) x) 0
  | .inr (false,y) => ordered w p q i j e
      (fun h => Split.mixed p (Mean.up h k) (Mean.up h l) (!q) y) 0
  | .inr (true,y) => ordered w p q i j e
      (fun h => Split.mixed p (Mean.up h l) (Mean.up h k) (!q) y) 0

def sumEnd (k l : Vec) (F : ∀ n, Weight n → Fin n → ℂ) : Tag → ℂ
  | .inl x => F 1 (Split.direct p k l (!q) x) 0
  | .inr (false,y) => F 2 (Split.mixed p k l (!q) y) 0
  | .inr (true,y) => F 2 (Split.mixed p l k (!q) y) 0

def plain (r e : ℝ) (k l : Vec) := sumEnd p q k l (fun _ => first w p q r e)
def osc (e : ℝ) (k l : Vec) (u : Bool) := sumEnd p q k l (fun _ => second w e (index p.m (!u)))

variable {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)
include hi hk hl in
theorem each (he : 0<e) (eq : mag i = mag j) (z : Tag) :
    Tendsto (fun h : ℝ => (arm w p q i j e k l z h - (h:ℂ)^3 * plain w p q (mag j) e k l z) /
       (h:ℂ)^(9/2:ℂ) + ∑ u : Bool, wave p q u h *
         (left p hj q w.a u * osc w p q e k l u z)) (𝓝[>] 0) (𝓝 0) := by
  have m {s t : Vec} (hs : 0<mag s) (ht : 0<mag t) (y : Bool) :=
    weighted_limit w p hi hj q he eq 0 (fun h => Split.mixed p (Mean.up h s) (Mean.up h t) (!q) y)
      (Split.mixed p s t (!q) y) (fun _ hh => mix_reg _ p _ _ (Mean.pos hh ht) _ _)
      (fun _ => mix_reg _ p s t ht (!q) y) (mixed_growth p ht hs (!q) y)
      (fun _ hh u => Mean.two _ hh (Span.ordered w hh u))
      (fun _ hh a t' v => Mean.mixed p hh hs ht (!q) y a t'
        ((v 0 (mem_univ _)).2.trans_lt (back w _).hb)
        ((v 1 (mem_univ _)).2.trans_lt (back w _).hb))
  rcases z with x|⟨_|_,y⟩
  · exact weighted_limit w p hi hj q he eq 0 (fun h => Split.direct p (Mean.up h k) (Mean.up h l) (!q) x)
      (Split.direct p k l (!q) x) (fun _ _ => direct_reg _ p _ _ _ _)
      (fun _ => direct_reg _ p _ _ _ _) (direct_growth p hl hk (!q) x)
      (fun _ hh u f _ => Mean.one _ hh (Span.ordered w hh u) f)
      (fun _ hh a t v => Mean.direct p hh hk hl (!q) x a t
        ((v 0 (mem_univ _)).2.trans_lt (back w _).hb))
  · exact m hk hl y
  · exact m hl hk y

lemma off (G : Weight n) : tilt 0 G = G := by
  funext a t
  simp [tilt,switch]

lemma off_arm (hh : 0<h) (z : Tag) :
    arm w p q i j 0 k l z h = Spectrum.arm w p q i j 0 k l z h := by
  rcases z with x|⟨_|_,y⟩ <;> simp only [arm,ordered,Spectrum.arm,orderedArm,dite_eq_left hh,
    zero_div,no_damping,off]

lemma release {G : Weight n} {B : Bool → Wave} (r : Fin n) (u : acceptable w G)
    (v : ∀ b, ContinuousOn (B b) (Icc w.a w.b)) :
    Tendsto (fun e => against w (tilt e G) r B) (𝓝[>] 0) (𝓝 (against w G r B)) := by
  apply tendsto_finsetSum
  intro z _
  let F := fun y : Times n => G z y * B (z r) (y r)
  have g : Integrable F (Window.base (window w) n) :=
    on_box ((u z).mul ((v _).comp (continuous_apply r).continuousOn (fun _ j => j r (mem_univ _))))
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ g.norm ?_
  · refine .of_forall fun e => ?_
    have c : Continuous (switch (n := n) e) := by unfold switch length; fun_prop
    exact (on_box ((c.continuousOn.mul (u z)).mul ((v _).comp (continuous_apply r).continuousOn
      (fun _ j => j r (mem_univ _))))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e he
    apply Eventually.of_forall
    intro y
    change ‖tilt e G z y * B (z r) (y r)‖ ≤ ‖F y‖
    rw [tilt,mul_assoc,norm_mul,switch,norm_real,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (mem_Ioi.mp he).le ((norm_nonneg _).trans (above y)))))
  · apply Eventually.of_forall
    intro y
    have c : Continuous (fun e => tilt e G z y * B (z r) (y r)) := by unfold tilt switch;fun_prop
    simpa [off] using c.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto

include hk hl hi hj in
theorem fixed_arm {h : ℝ} (hh : 0<h) (eq : mag i = mag j) (z : Tag) :
    Tendsto (fun e => arm w p q i j e k l z h) (𝓝[>] 0) (𝓝 (arm w p q i j 0 k l z h)) := by
  have r : Tendsto (fun e => e/h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).div_const h
    · filter_upwards [self_mem_nhdsWithin] with e he using div_pos he hh
  rw [off_arm w p q hh z,Spectrum.zero_arm w p q hh z]
  rcases z with a|⟨_|_,y⟩ <;> simp only [arm,ordered,dite_eq_left hh,outsideTag] <;>
    apply tendsto_finsetSum <;> intro x _ <;>
    have v := fun b => Mean.clean_cont (phys w hh) p hi hj q b eq x
  · exact (release _ 0 (direct_reg _ p _ _ _ _) v).comp r
  · exact (release _ 0 (mix_reg _ p _ _ (Mean.pos hh hl) _ _) v).comp r
  · exact (release _ 0 (mix_reg _ p _ _ (Mean.pos hh hk) _ _) v).comp r
end MWZ.Tilt
