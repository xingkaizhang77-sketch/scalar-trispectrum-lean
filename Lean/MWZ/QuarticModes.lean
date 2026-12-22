module
public import MWZ.QuarticLamp
/-! Domination of the exact source integral with both quadratic mixings, uniformly in the soft momentum. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}


open Clock.Bulk.SoftRetarded MWZ.FiniteCollapsed

variable (p : Model) (a : Bool)
lemma L_reg (k : ℝ) : Bulk.Reg (L a k) :=
  (Dyson.leg k a).cf.const_mul _

lemma D_family : Family (D p a) := by
  have u := (ExpTail.var.mul ExpTail.var).mul (ExpTail.const (1/4))
  refine ⟨fun k hk => ((L_reg a k).sub continuousOn_const).div_const _,_,u,
    (continuousOn_id.mul continuousOn_id).mul continuousOn_const,fun k hk t _ => ?_⟩
  apply (D_bound p a hk.1 t).trans
  exact (mul_le_of_le_one_left (by positivity) (Real.rpow_le_one hk.1.le hk.2
    (by norm_num : (0:ℝ) ≤ 1/2))).trans_eq (by ring)

lemma R_family : Family (fun k _ => R p k) :=
  Family.bounded (fun _ _ => continuousOn_const) (C:=1) (fun _ h _ _ => by
    rw [R_norm p h.1];exact Real.rpow_le_one h.1.le h.2 (by norm_num))

include p in
lemma L_family : Family (L a) := by
  apply ((Family.const N).add ((R_family p).mul (D_family p a))).congr
  intro k h t _
  rw [D,mul_div_cancel₀ _ (R_ne p h.1)]
  ring

lemma Family.fixed {F : ℝ → Wave} (r : Family F) : Family (fun _ => F 1) := by
  have h : (1:ℝ) ∈ small := ⟨zero_lt_one,le_rfl⟩
  obtain ⟨_,p,m,y⟩ := r.dom
  exact ⟨fun _ _ => r.reg 1 h,_,p,m,fun _ _ => y 1 h⟩

def E (p : Model) (P : Bool → Wave) (a : Bool) (k t : ℝ) :=
  External.pref p * (Bulk.power (3/2) t * gap p.l p.m p.c (P a) (k*t))

def A (p : Model) (v : ℝ) :=
  External.pref p * p.c * BD.g p.l p.m v

lemma channel_family (v : ℝ) : Family (fun k _ => External.channel p k v) := by
  apply Family.bounded (fun _ _ => continuousOn_const) (C:=‖A p v‖)
  intro k hk _ _
  rw [External.channel,norm_mul,External.amp_unit v hk.1,mul_one]
  exact le_rfl

lemma analytic_family : Family (fun _ => External.particular p 1) :=
  (Family.const (External.pref p)).mul
    ((Family.power (ix (-p.l))).mul (Family.const (weight (-p.l) p.m I (extNorm 1))))

variable {p} (hp : External.Physical p P)
include hp

theorem E_family : Family (E p P a) := by
  obtain ⟨C,d⟩ := gap_bound p.l p.m p.c (hp.growth a) (hp.asymptote a)
  refine (Family.const _).mul ((Family.power _).mul (Family.bounded ?_ (C:=C) ?_))
  · intro k hk
    exact (gap_cont p.l p.m p.c (hp.growth a).1).comp (f:=fun t => k*t)
      (continuous_const.mul continuous_id).continuousOn
      (fun _ ht => mul_neg_of_pos_of_neg hk.1 ht)
  · exact fun k hk t ht => d _ (mul_neg_of_pos_of_neg hk.1 ht)

lemma E_zero (ht : t<0) : Tendsto (fun k => E p P a k t) pos0 (𝓝 0) := by
  have h : Tendsto (gap p.l p.m p.c (P a)) future (𝓝 0) := hp.asymptote a
  simpa only [mul_zero,Function.comp_apply,E] using
    ((h.comp (near ht)).const_mul (Bulk.power (3/2) t)).const_mul (External.pref p)

lemma measured_family : Family (External.measured p P a) := by
  have f (v : ℝ) := (channel_family p v).mul (Family.power (Δ v))
  refine (((f p.m).add (f (-p.m))).add (E_family a hp)).congr ?_
  intro k hk t ht
  rw [External.expand _ _ _ hk.1 ht,Fintype.sum_bool]
  rfl

theorem physical_family : Family (fun k t => Triad.physical p a t k) := by
  apply (((R_family p).mul (measured_family a hp)).add (analytic_family p)).congr
  intro k hk t ht
  exact Triad.physical_eq hp a ht hk.1
end MWZ.Quartic
