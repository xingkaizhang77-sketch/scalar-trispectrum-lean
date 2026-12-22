module
public import MWZ.JoinFirst
import all Clock.ContactSurface
/-! Freeze the modulation at the terminal value only after proving its
pointwise limit for each starting time. It still has zero past average. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Join
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe

lemma frozen {r m s : ℝ} {u du : Wave} {f : ℝ → Wave}
    (h : Modulation f) (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hr : 0 < r) (hs : s^2=1) (hm : m ≠ 0) :
    First (Moving.sample m r s u du f) 0 := by
  let g := fun (t _ : ℝ) => f t 0
  have r₁ : Modulation g := by
    obtain ⟨M,v,b⟩ := h.uniform
    exact ⟨fun _ _ => h.continuous 0 le_rfl,⟨M,v,fun t _ ht _ => b t 0 ht le_rfl⟩,
      fun _ _ => tendsto_const_nhds,h.smooth,h.rate⟩
  refine make (f := fun a => Initial.single m r s u du (-a) * f (-a) 0) ?_
    (read_moving r₁ hu bd hr hs hm)
  intro a ha
  apply ((h.limit _ (neg_pos.mpr ha)).const_mul _).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [closing,dite_eq_left (show a<0 ∧ t<0 from ⟨ha,ht⟩),restrictTo,Moving.sample]

variable (p : Model) {j : Vec} (hj : 0 < mag j) (q y : Bool) {v : ℝ}
    (hv : v^2 = p.m^2)
include hv
theorem past_branch (a : Bool) :
    First (fun w => boundary w p hj q y a v w.a) 0 := by
  let V := asVacuum (vacuumAt p hj) hv
  have hn := ne p hv
  cases a
  · have u := (frozen (moving_coeff p q y V.negative V.negData hn)
      V.free V.posData hj (by norm_num) hn).scale (extNorm (mag j))
    rw [mul_zero] at u
    apply u.change
    intro w _
    obtain ⟨_,_,a,b⟩ := start_data p hj q y hv w
    have z := Initial.flux_eq (m := v) (mag j) 1 (by norm_num) V.u V.du
      (Split.hard w p hj q y false).f (Split.hard w p hj q y false).v (extNorm (mag j))
      _ w.ha a b
    simp only [ofReal_one] at z
    change flux _ _ (external (mag j) 1 (by norm_num)).f (external (mag j) 1 (by norm_num)).v
      _ _ _ = extNorm (mag j) * Moving.sample _ _ _ _ _ _ _
    rw [show (external (mag j) 1 (by norm_num)) = light (mag j) 1 (extNorm (mag j)) (by norm_num) from rfl,z]
    simp only [Moving.sample,V,mul_assoc]
  · have u := (frozen (moving_coeff p q y V.free V.posData hn)
      V.negative V.negData hj (by norm_num) hn).scale (extNorm (mag j))
    rw [mul_zero] at u
    apply u.change
    intro w _
    obtain ⟨a,b,_,_⟩ := start_data p hj q y hv w
    have z := Initial.flux_eq (m := v) (mag j) (-1) (by norm_num) V.v V.dv
      (Split.hard w p hj q y true).f (Split.hard w p hj q y true).v (extNorm (mag j))
      _ w.ha a b
    simp only [ofReal_neg,ofReal_one] at z
    change flux _ _ (external (mag j) (-1) (by norm_num)).f (external (mag j) (-1) (by norm_num)).v
      _ _ _ = extNorm (mag j) * Moving.sample _ _ _ _ _ _ _
    rw [show (external (mag j) (-1) (by norm_num)) = light (mag j) (-1) (extNorm (mag j)) (by norm_num) from rfl,z]
    simp only [Moving.sample,V,mul_assoc]

theorem past_edge (a : Bool) :
    First (fun w => localEdge w p hj q y a v w.a) 0 := by
  let r := mag j
  let l := Split.freq p q
  let U := Dyson.leg r a
  have h := light_data r (Dyson.branchSign a) (Dyson.branch_sq a)
  have k := past_zero l v (add_pos hj hj) (Dyson.branch_sq a) (h.prod h).field
  have k₁ := only_past (f := fun t => SK.endpoint l v ((U.f*U.f)) t) k
  have z := (past_branch p hj q y hv a).add
    (k₁.scale (if y then srcCoef p q y/2 else 0))
  simp only [mul_zero,add_zero] at z
  apply z.change
  intro w _
  cases y <;> simp only [localEdge,ite_true,ite_false,Bool.false_eq_true,SK.endpoint,
    U,l,Dyson.leg,r,zero_mul]

end MWZ.Join
