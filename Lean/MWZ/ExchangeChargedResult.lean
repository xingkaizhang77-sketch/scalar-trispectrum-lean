module
public import MWZ.ExchangeChargedTest
public import MWZ.ExchangeChargedLate
/-! Simultaneous two-time hard integrations. For each actual q,
integrate the inner charged time, remove its switch, integrate
the current time and remove its switch before extracting either
soft oscillation. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier
variable {p : Model} {P : Bool → Wave} {a : Bool} {h r : ℝ → ℝ} {F : Bool → ℝ → Wave}
  {A : Wave}

def outer (p : Model) (a : Bool) (r h : ℝ → ℝ) (F : Bool → ℝ → Wave) (A : Wave) :=
  fromCurrent (fun q x => A q * (exp (freqAt r a q*x) * phys p a h F q x))

theorem last {X : ℝ → Wave} {B : ℝ → ℝ}
    (reg : ∀ q, Reg (X q))
    (b : ∀ q t, t∈ExchangeLate.late → ‖X q t‖ ≤ B q)
    (j : Tendsto B pos0 (𝓝 (B 0)))
    (h : ∀ t ∈ ExchangeLate.late, Tendsto (fun q => X q t) pos0 (𝓝 (X 0 t))) :
    FinalTime (fromCurrent X) := by
  have l (q) := finalTime (X:=fun _ => X q) (fun _ => reg q) (fun _ => b q)
    (fun _ _ => tendsto_const_nhds)
  refine ⟨fun q _ => current_reg (reg q),fun q e he => (l q).envelope 0 e he,
    fun q => (l q).fixed 0,⟨B 0 + 1,?_⟩,fun t ht => ((h t ht).const_mul _).div_const _,
    fun q => current_reg (reg q)⟩
  filter_upwards [j.eventually (ge_mem_nhds (lt_add_one (B 0)))] with q hq
  intro t ht
  have i := neg_pos.mpr ht.2
  rw [fromCurrent,norm_mul,norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg ht.2,
    damping,ofReal_zero,neg_zero,zero_mul,exp_zero,add_zero,mul_one,one_mul,
    Bulk.power,norm_cpow_eq_rpow_re_of_pos i,show (3/2:ℂ).re = 3/2 by norm_num]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ((b q t ht).trans hq)
    (sq_nonneg _)) (Real.rpow_nonneg i.le _)).trans_eq
  rw [ExchangeLate.profile,show -(1/2:ℝ) = 3/2 - (2:ℕ) by norm_num,Real.rpow_sub i,Real.rpow_natCast]
  ring

variable (dr : Tendsto r pos0 (𝓝 (r 0))) (pr : 0<r 0)
  (hs : Scales h (fun _ => 1)) (s : Routed p P a r h F) (z : Local p a h F)
  (m : Tendsto A pos0 (𝓝 (A 0)))
include dr hs s z m
theorem finish : FinalTime (outer p a r h F A) := by
  obtain ⟨B,b⟩ := z.bound
  obtain ⟨M,n,w⟩ := field_bound p
  have j := glue hs.pos z s
  have l : Tendsto (leftConst p a h F) pos0 (𝓝 (leftConst p a h F 0)) := (s a).right.moves
  have d : Tendsto (rightConst p a h F) pos0 (𝓝 (rightConst p a h F 0)) := (s (!a)).left.moves
  have k := freq_at a dr
  apply last (B:=fun q => ‖A q‖ * (B+ M*‖leftConst p a h F q‖ + M*‖rightConst p a h F q‖))
  · intro q
    have e := field_reg p a (hs.pos q)
    have y : Reg (phys p a h F q) := by
      apply (((z.loc q).add (e.1.mul continuousOn_const)).sub (e.2.mul continuousOn_const)).congr
      exact fun x hx => ((j q).2 x hx).1
    exact continuousOn_const.mul ((continuous_const.mul continuous_ofReal).cexp.continuousOn.mul y)
  · intro q t ht
    have lip := w a _ (hs.pos q) _ ht.2
    have y := mul_le_of_le_one_right n (Real.rpow_le_one
      (neg_pos.mpr ht.2).le (show -t≤1 by linarith [ht.1]) (by norm_num : (0:ℝ)≤3/2))
    rw [norm_mul,norm_mul,k.unit,one_mul,((j q).2 t ht.2).1]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    apply add_le_add _ (mul_le_mul_of_nonneg_right (lip.2.trans y) (norm_nonneg _))
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add (b q t ht) (mul_le_mul_of_nonneg_right (lip.1.trans y) (norm_nonneg _))
  · exact m.norm.mul (((l.norm.const_mul M).const_add B).add (d.norm.const_mul M))
  intro t ht
  have e := changes p a (hs.pos 0) ht.2
  have i := ((z.point t ht).add ((e.1.tendsto.comp hs.limits.1).mul l)).sub
    ((e.2.1.tendsto.comp hs.limits.1).mul d)
  apply m.mul
  apply ((k.moves.mul_const _).cexp).mul
  simpa only [Function.comp_def,← ((j _).2 t ht.2).1,L,R] using! i

include pr in
theorem resolved (hp : Physical p P) (ha : p.α≠0) :
    (∀ q, Inside p a h F q) ∧ Result p P a (outer p a r h F A) (outer p a r h F A 0) := by
  refine ⟨fun q => (glue hs.pos z s q).1,apply_matched hp ha ?_ (finish dr hs s z m)⟩
  have y : Tendsto (freeConst p a h F) pos0 (𝓝 (freeConst p a h F 0)) :=
    (z.move.add (s a).left.moves).sub (s (!a)).left.moves
  apply (((s a).retarded.plus ((right_fits hp ha a dr pr hs).scale y)).scale m).equal
  intro q x hx
  rw [((glue hs.pos z s q).2 x (neg hx)).2,Wedge]
  ring

end MWZ.ExchangeCharged
