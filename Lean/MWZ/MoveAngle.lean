module
public import MWZ.MoveSpatial
public import MWZ.MoveClock
open Complex Filter Asymptotics Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Moving
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed

variable (p : Model) {i j : Vec} {ks : ℝ}
def keep (ks : ℝ) (i j : Vec) (q : Bool) (w : Cutoffs) :=
  weighted ks p.m fun a v => localCT p j q a v w - common p i j q a v w
def withAngle (ks : ℝ) (i j : Vec) (q : Bool) (e r : ℝ) : Data :=
  fun b a => observation (fun w => stub w p ks i j q b a + keep p ks i j q w b a) e r
def atScale (ks : ℝ) (k : ℝ) (q : Bool) :=
  weighted ks p.m fun a v =>
    let E := Split.endpoint p q v
    phase a * size k E.w * E.answer (phase a)
def offset (ks k : ℝ) (q : Bool) :=
  weighted ks p.m (spatialValue p k q)
def atAngle (ks k : ℝ) (q : Bool) : Data :=
  fun b a => atScale p ks k q b a - (ks:ℂ)^2 * offset p ks k q b a

theorem full_side (hj : 0 < mag j) (eq : mag i = mag j) (hs : 0 < ks)
    (mass : mag (i+j) = ks) (q b a : Bool) :
    Evaluates (fun e r => withAngle p ks i j q e r b a) (atAngle p ks (mag j) q b a) := by
  have hi : 0 < mag i := eq.symm ▸ hj
  have h (u : Bool) := ((read_raw p hj eq q a (v := index p.m u)
    (by cases u <;> simp [index])).add
      ((read_spatial p i j q a (index p.m u) hj).scale (-1))).scale (amp ks p.m b u)
  suffices t : Reads (fun w => stub w p ks i j q b a + keep p ks i j q w b a)
      (atAngle p ks (mag j) q b a) from t.2
  convert reads_window ((h true).add (h false)) (G :=
    fun w => stub w p ks i j q b a + keep p ks i j q w b a) ?_ using 1
  · simp only [atAngle,atScale,offset,weighted,Fintype.sum_bool,out,mass]
    ring
  intro w _
  simp only [actual w p hi hj q hs,keep,weighted,Fintype.sum_bool,cutBranch,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

abbrev small (f : Wave) := f =O[𝓝[>] 0] fun x : ℝ => x^2
abbrev bdd (f : Wave) := f =O[𝓝[>] 0] fun _ => (1:ℝ)
structure Near (f g : Wave) : Prop where
  left : bdd f
  right : bdd g
  delta : small (fun s => f s-g s)

variable {f g r t : Wave}
lemma Near.add (a : Near f g) (b : Near r t) :
    Near (fun s => f s + r s) (fun s => g s + t s) := by
  refine ⟨a.left.add b.left,a.right.add b.right,?_⟩
  apply (a.delta.add b.delta).congr_left
  intro x
  ring

lemma Near.mul (a : Near f g) (b : Near r t) :
    Near (fun s => f s * r s) (fun s => g s * t s) := by
  refine ⟨by simpa only [one_mul] using a.left.mul b.left,
    by simpa only [one_mul] using a.right.mul b.right,?_⟩
  have m := a.delta.mul b.left
  have n := a.right.mul b.delta
  simp only [mul_one,one_mul] at m n
  apply (m.add n).congr_left
  intro x
  ring

lemma branch_bdd (m : ℝ) (b : Bool) (H : Bool → ℝ → ℂ) (a : Bool) :
    bdd (fun s => weighted s m H b a) := by
  have h (u : Bool) : bdd (fun s => amp s m b u * H a (index m u)) := by
    apply IsBigO.of_bound (‖amp 1 m b u‖*‖H a (index m u)‖)
    filter_upwards with x
    cases b <;> cases u <;> simp [amp,term,Modes.osc,ix,norm_exp]
  simp only [weighted,Fintype.sum_bool]
  exact (h true).add (h false)

theorem side_near (k : ℝ) (q b a : Bool) :
    Near (fun s => atAngle p s k q b a) (fun s => atScale p s k q b a) := by
  have e : bdd (fun s => atScale p s k q b a) := branch_bdd _ _ _ _
  have d : bdd (fun s => offset p s k q b a) := branch_bdd _ _ _ _
  have h : small (fun s => (s:ℂ)^2 * offset p s k q b a) := by
    have z : small (fun s => (s:ℂ)^2) := by
      apply IsBigO.of_bound 1
      filter_upwards with x
      simp
    simpa only [mul_one] using z.mul d
  have g : (fun x : ℝ => x^2) =O[𝓝[>] 0] fun _ => (1:ℝ) := by
    apply IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with x hx h1
    change 0 < x at hx
    simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x),abs_one,one_mul]
    nlinarith
  refine ⟨e.sub (h.trans g),e,?_⟩
  apply h.neg_left.congr_left
  intro s
  unfold atAngle
  ring
end MWZ.Moving
