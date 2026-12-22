module
public import MWZ.TraceLimit
/-! Late expansion of the entire seven-term sum. Remove the phase with
no mass dependence and exhibit both homogeneous powers. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Trace
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model) {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j)
    (q b : Bool) {t a : ℝ}

def directPhase (k : ℝ) (t : ℝ) :=
  (∑ u : Bool, let v := index p.m u
    (-deltaWeight p.m 1 u u)*I*plainCoef p*(extNorm k^2 / Clock.s (Split.freq p q+v))) *
      Bulk.power (ix (Split.freq p q)) t

def emitted (X : Block) : Bool → Wave := fun _ t =>
  ∑ u : Bool, (deltaWeight p.m 1 u u * X true (index p.m u)) *
    Bulk.power (Δ (index p.m (!u))) t

def smallPart (ha : a < 0) (z : ℝ × ℝ) :=
  ∑ u : Bool, Order.basis p u z.1 *
    (finite p hi hj q b ha (index p.m u) z - Flux.atStart p hj q a true (index p.m u))

def residual (w : Cutoffs) (b : Bool) (t : ℝ) :=
  directPhase p q (mag j) t + smallPart p hi hj q b w.ha (t,w.b)

theorem at_vertex (w : Cutoffs) (eq : mag i = mag j) (ht : t ≤ w.b) :
    (∑ x : Order.Tag, Order.clean w p i j q x b t) =
      residual p hi hj q w b t - emitted p (Flux.atStart p hj q w.a) b t := by
  rw [all7 w p hi hj q b (ht.trans_lt w.hb),residual,directPhase,smallPart,emitted,
    Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [separate w p hi hj q b eq ht (Flux.index_sq u p),mul_add,
    show Order.basis p u t * simple p (mag j) q (index p.m u) t = _ from
      no_heavy p (mag j) q u (ht.trans_lt w.hb)]
  simp only [Order.basis,Flux.index_not]
  ring

def envelope (t : ℝ) := Bulk.power (3/2) t

lemma basis_bound (u : Bool) :
    (fun z : ℝ × ℝ => Order.basis p u z.1 / envelope z.1) =O[two] fun _ => (1:ℂ) := by
  apply IsBigO.of_bound ‖deltaWeight p.m 1 u u‖
  filter_upwards [left.eventually self_mem_nhdsWithin] with z hz
  have n : 0 < -z.1 := neg_pos.mpr hz
  simp only [Order.basis,envelope,Bulk.power,norm_div,norm_mul,norm_neg,norm_one,
    norm_cpow_eq_rpow_re_of_pos n]
  simp only [Δ,ix,add_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,sub_zero,
    add_zero,mul_one]
  have g := Real.rpow_pos_of_pos n ((3/2:ℂ).re)
  field_simp
  exact le_rfl

theorem smaller (eq : mag i = mag j) (ha : a < 0) :
    Tendsto (fun z => smallPart p hi hj q b ha z / envelope z.1) two (𝓝 0) := by
  have k (u : Bool) := (late p hi hj q b eq ha (Flux.index_sq u p)).sub_const
    (Flux.atStart p hj q a true (index p.m u))
  simp only [sub_self] at k
  have e (u : Bool) : Tendsto (fun z : ℝ × ℝ => Order.basis p u z.1 *
      (finite p hi hj q b ha (index p.m u) z - Flux.atStart p hj q a true (index p.m u)) /
      envelope z.1) two (𝓝 0) := by
    have h := (basis_bound p u).mul (isBigO_refl (fun z =>
      finite p hi hj q b ha (index p.m u) z - Flux.atStart p hj q a true (index p.m u)) two)
    simp only [one_mul,div_mul_eq_mul_div] at h
    exact h.trans_tendsto (k u)
  simpa only [smallPart,Finset.sum_div,Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ (fun u _ => e u))
end MWZ.Trace
