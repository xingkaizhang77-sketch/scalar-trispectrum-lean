module
public import MWZ.MovePaper
open Complex Filter Asymptotics Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Moving
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed

lemma amp_near (m : ℝ) (b u : Bool) :
    Near (fun s => amp s m b u) (fun s => amp s m b u) := by
  have h : bdd (fun s => amp s m b u) := by
    apply IsBigO.of_bound ‖amp 1 m b u‖
    filter_upwards with x
    cases b <;> cases u <;> simp [amp,term,Modes.osc,ix,norm_exp]
  exact ⟨h,h,IsBigO.of_bound 0 (.of_forall (fun _ => by simp))⟩

variable (p : Model)
lemma branch_near (j : Vec) (q a : Bool) (v : ℝ) :
    Near (fun s => score p s j q a v) (fun _ => out p j q a v) := by
  have e (c : ℂ) : bdd (fun _ => c) :=
    IsBigO.of_bound ‖c‖ (.of_forall (fun _ => by simp))
  have h : small (fun s => (s:ℂ)^2 * spatialValue p (mag j) q a v) := by
    apply IsBigO.of_bound ‖spatialValue p (mag j) q a v‖
    filter_upwards with x
    simp [mul_comm]
  have g : (fun x : ℝ => x^2) =O[𝓝[>] 0] fun _ => (1:ℝ) := by
    apply IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with x hx h1
    change 0 < x at hx
    simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x),abs_one,one_mul]
    nlinarith
  refine ⟨(e _).sub (h.trans g),e _,?_⟩
  apply h.neg_left.congr_left
  intro x
  unfold score
  ring

def pairValue (j l : Vec) (ks : ℝ) (u : Bool) :=
  ∑ q : Bool, joinedAt ks p.m u (score p ks j q) (score p ks l (!q))
theorem component (j l : Vec) (u : Bool) :
    Near (fun s => pairValue p j l s u) (fun s => signalPair p j l s u) := by
  have d (q : Bool) :=
    ((amp_near p.m true u).mul (amp_near p.m false u)).mul
      (((branch_near p j q true (index p.m u)).add (branch_near p j q false (index p.m u))).mul
        ((branch_near p l (!q) true (index p.m u)).add (branch_near p l (!q) false (index p.m u))))
  simp only [pairValue,signalPair,Fintype.sum_bool]
  exact (d true).add (d false)

def extraAngle (j l : Vec) (ks : ℝ) :=
  (∑ u : Bool, pairValue p j l ks u) - ∑ u : Bool, signalPair p j l ks u

theorem extra_small (j l : Vec) : small (extraAngle p j l) := by
  unfold extraAngle
  simp only [Fintype.sum_bool]
  exact ((component p j l true).add (component p j l false)).delta

def observed (ks : ℝ) (i j k l : Vec) : InIn.Reg := fun e r =>
  ∑ u : Bool, ∑ q : Bool, nonlocalRaw p ks i j k l q u e r

theorem nonlocal_finite {i j k l : Vec} {ks : ℝ} (hj : 0 < mag j) (hl : 0 < mag l)
    (ij : mag i = mag j) (kl : mag k = mag l)
    (left : mag (i+j)=ks) (right : mag (k+l)=ks) (hs : 0 < ks) (ha : p.α ≠ 0) :
    Evaluates (observed p ks i j k l)
      ((a24 p.α p.Λ p.c p.l p.m (mag j) (mag l) ks:ℂ) + extraAngle p j l ks) ∧
    small (extraAngle p j l) := by
  refine ⟨?_,extra_small p j l⟩
  rw [← both p j l hj hl ha hs,extraAngle,add_sub_cancel]
  have z := nonlocal_read p hj hl ij kl left right
  unfold observed
  simp only [pairValue,Fintype.sum_bool]
  exact ((z true true).add (z false true)).add ((z true false).add (z false false))
end MWZ.Moving
