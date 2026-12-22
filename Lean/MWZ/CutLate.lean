module
public import MWZ.CutTurn
import all MWZ.CutTurn
import all Clock.CommonLate
/-! The future boundary after the *actual* time ordering has selected
a common weight. Both signed exponents, either orientation and source. -/
open Complex MeasureTheory Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Window.Split
variable {r m v : ℝ} (p : Model) {j : Vec} (hj : 0 < mag j)

def asVacuum (V : Vacuum r m) (hv : v^2=m^2) : Vacuum r v :=
  { V with
    free := by
      refine ⟨V.free.d,fun x hx => ?_⟩
      have h : potential r (Δ v) x = potential r (Δ m) x := by
        have e : (v:ℂ)^2 = (m:ℂ)^2 := by exact_mod_cast hv
        unfold potential Δ ix
        linear_combination -I^2*e
      rw [h]
      exact V.free.dd x hx }

lemma at_turn (q y : Bool) (hv : v^2 = p.m^2) (w : Cutoffs) :
    boundary w p hj q y true v w.b - boundary w p hj q y false v w.b =
    CommonLate.edge (asVacuum (vacuumAt p hj) hv).kernel
      (source p (mag j) q y true) (source p (mag j) q y false) w := by
  let V := vacuumAt p hj
  let F := source p (mag j) q y
  let U := Dyson.leg (mag j)
  have h := glue (w.window 0 p.m) V.kernel _ _
    (regular p (mag j) q y true) (regular p (mag j) q y false)
  have e : (hard w p hj q y true).f w.b =
      junction V.kernel (F true) (F false) w.a V.kernel.u V.kernel.v w.b := h.1
  have d : (hard w p hj q y true).v w.b =
      junction V.kernel (F true) (F false) w.a V.kernel.du V.kernel.dv w.b := h.2.2.1
  obtain ⟨a,b⟩ := gluing w p hj q y
  simp only [boundary,flux,a,b,e,d,junction,turn,Pi.sub_apply,CommonLate.edge,OuterCut.upper,
    OuterCut.boundary,OuterCut.inner,mul_neg,← sub_eq_add_neg]
  rfl

lemma contact_decay (l r v : ℝ) :
    Tendsto (fun t : ℝ => (-1/(t:ℂ))^3 * Bulk.power (Δ v) t * Bulk.power (ix l) t *
      (((Dyson.leg r true).f*(Dyson.leg r true).f) t -
        ((Dyson.leg r false).f*(Dyson.leg r false).f) t)) future (𝓝 0) := by
  have u := light_jet r (-1) (extNorm r) (by norm_num)
  have z := light_jet r 1 (extNorm r) (by norm_num)
  have d := quad.decay ((u.prod u).value.sub (z.prod z).value) v
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := d.norm
  rw [norm_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [sub_sub_sub_cancel_right,norm_mul,norm_div,norm_pow,norm_neg,norm_one,
    CommonLate.phase_one l t ht,mul_one]
  congr 1
  ring

theorem future_zero (q y : Bool) (hv : v^2 = p.m^2) {ι : Type} {f : Filter ι}
    (c : ι → Cutoffs) (hb : Tendsto (fun i => (c i).b) f future)
    (h : ∀ᶠ i in f, (c i).a ≤ (c i).b ∧ (-(c i).a)*(-(c i).b) ≤ 1) :
    Tendsto (fun i => localEdge (c i) p hj q y true v (c i).b -
      localEdge (c i) p hj q y false v (c i).b) f (𝓝 0) := by
  have hm : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  have hn : v ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide)] at hv
    exact pow_ne_zero 2 hm hv.symm
  obtain ⟨K,_,b⟩ := CommonLate.edge_bound (asVacuum (vacuumAt p hj) hv) hn
    (source_ok p _ q y true) (source_ok p _ q y false)
  have hz : Tendsto (fun i => boundary (c i) p hj q y true v (c i).b -
      boundary (c i) p hj q y false v (c i).b) f (𝓝 0) := by
    have e := CommonLate.decay (mag j) v
    have d := (((e.1.comp hb).norm.add (e.2.comp hb).norm).const_mul K)
    rw [norm_zero,add_zero,mul_zero] at d
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ d
    filter_upwards [h,hb.eventually (mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)))] with i hi hl
    rw [at_turn p hj q y hv]
    exact b _ hi.1 (le_of_lt hl) hi.2
  have hd := hz.add (((contact_decay (freq p q) (mag j) v).comp hb).const_mul
    (if y then srcCoef p q y/2 else 0))
  rw [mul_zero,add_zero] at hd
  apply hd.congr'
  filter_upwards with i
  cases y <;> simp only [Function.comp_apply,localEdge,ite_true,Bool.false_eq_true,ite_false] <;> ring
end MWZ.Window.Split
