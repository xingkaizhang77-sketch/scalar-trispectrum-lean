module
public import MWZ.RimCut
public import MWZ.MomentAll
import all Clock.BDModeWindow
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late

open QFT.InIn Clock.BD.Schlafli
variable {n u v : ℕ} {s m e l h a d x A : ℝ} {G : Split.Weight n} {i j : Fin n} {w W : Cutoffs}
  (σ : Fin u ⊕ Fin v ≃ Fin n) (b : Bool)

def integrand (m s h e : ℝ) (G : Split.Weight n) (i j : Fin n) (y : ℝ) (t : Times n) :=
  (Tilt.switch e t * raw m s G i j t) * Sample.extra (y/h) σ b t

lemma basic (hs : 0<s) (hm : m≠0) (r : Regular G) (w : Cutoffs) (e h y : ℝ) :
    Integrable (integrand σ b m s h e G i j y) (base (window w) n) ∧
    segment w (Tilt.tilt e (Sample.side (y/h) σ b G)) i j (mode s m) =
      ∫ t, integrand σ b m s h e G i j y t ∂base (window w) n := by
  have f : Reg (mode s m) :=
    fun _ ht => ((free hs hm).d _ ht).continuousAt.continuousWithinAt
  let V := Tilt.tilt e (Sample.side (y/h) σ b G)
  have T : Regular V := fun v a =>
    (show Continuous (Tilt.switch (n := n) e) by unfold Tilt.switch Tilt.length;fun_prop).continuousOn.mul
      (Sample.reg (y/h) σ b r v a)
  have u (a : Signs n) : Integrable (fun t => V a t * Dline (mode s m) a t i j) (base (window w) n) :=
    on_box ((T w a).mul (line_reg f a i j))
  have z : integrand σ b m s h e G i j y =
      fun t => ∑ a, V a t * Dline (mode s m) a t i j := by
    funext t
    simp only [integrand,raw,V,Finset.mul_sum,Finset.sum_mul,Tilt.tilt,Sample.side]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ = _ * rline (mode s m) (t i) (t j) (a i) (a j)
    ring
  rw [z,integral_finsetSum _ (fun a _ => u a)]
  exact ⟨integrable_finsetSum _ (fun a _ => u a),rfl⟩

lemma switch_mono (he : l≤e) (t : Times n) :
    ‖Tilt.switch e t‖ ≤ ‖Tilt.switch l t‖ := by
  have r : 0 ≤ Tilt.length t := Finset.sum_nonneg fun _ _ => norm_nonneg _
  simp only [Tilt.switch,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr

lemma part (hu : u≤4) (hv : v≤4) (z : Slab w W x) (hh : 0<h) (ha : 0≤a)
    (hd : 0≤d) (h1 : d≤1) (hl : 0<l) (hu' : l≤1) (he : l≤e)
    (hs : 0<s) (hm : m≠0) (r : Regular G) (c : 0≤A) (v : Global m s h A G i j) :
    ‖Moment.diff d (fun y => segment w (Tilt.tilt e (Sample.side (y/h) σ b G)) i j (mode s m)) 2 a -
      Moment.diff d (fun y => segment W (Tilt.tilt e (Sample.side (y/h) σ b G)) i j (mode s m)) 2 a‖ ≤
      (16/h^2 * (A/l^31/h^31))*x^((1:ℝ)/8)*size n := by
  let F := integrand σ b m s h e G i j
  have p (X : Cutoffs) := Moment.sub_int (F:=F)
    (fun y _ => (basic σ b hs hm r X e h y).1) hd 2 a ha
  have q (X : Cutoffs) : (fun y => segment X (Tilt.tilt e (Sample.side (y/h) σ b G)) i j (mode s m)) =
      fun y => ∫ t, F y t ∂base (window X) n := funext fun y => (basic σ b hs hm r X e h y).2
  rw [q w,q W,(p w).2,(p W).2]
  apply slab_est z (by positivity) _ (fun X => (p X).1)
  intro t ht
  unfold F integrand
  rw [Moment.diff_mul,norm_mul,norm_mul]
  calc
    _ ≤ ‖Tilt.switch l t‖ * ‖raw m s G i j t‖ * (16/h^2 * ‖t‖^2) := by
      gcongr
      · exact switch_mono he _
      · exact second σ b hu hv hh ha hd h1 t
    _ = 16/h^2 * (‖Tilt.switch l t‖ * (‖t‖^2 * ‖raw m s G i j t‖)) := by ring
    _ ≤ _ := by
      rw [mul_assoc (16/h^2) (A/l^31/h^31)]
      exact mul_le_mul_of_nonneg_left (v l hl hu' t ht) (by positivity)

end MWZ.Rim
