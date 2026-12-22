module
public import MWZ.EndPair
/-! The later vertex has to be summed before bounding the integrand
at zero. This step includes the non-derivative mixing. -/
open Complex Filter MeasureTheory Set Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Branch
open MWZ.Past
open MWZ.Window MWZ.Window.Split MWZ.Window.Late
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)

include hl in
lemma second_cont (k : Vec) (b a : Bool) : ContinuousOn (selected p q k l y v a₀ b a) (Ioi 0) := by
  have m : ContinuousOn (fun t => mode (mag l) p.m (-t)) (Ioi 0) := by
    have h := free hl (Action.mu_pos p.principal).ne'
    exact fun x hx => ((h.d (-x) (neg_lt_zero.mpr hx)).continuousAt.comp
      continuousAt_id.neg).continuousWithinAt
  have r : ContinuousOn (fun t => massive (!a) (mag l) p.m t) (Ioi 0) := by
    unfold massive
    split
    · exact continuous_star.continuousOn.comp m (mapsTo_univ _ _)
    · exact m
  have s (j : Source) (d : Bool) : ContinuousOn (fun t : ℝ => ins p j d (-t)) (Ioi 0) :=
    continuousOn_const.mul ((continuous_factor p j).comp continuous_neg.continuousOn
      (fun _ h => neg_lt_zero.mpr h))
  have u : ContinuousOn (fun t => Bulk.power (Δ v) (-t)) (Ioi 0) := by
    simp only [Bulk.power,neg_neg]
    exact fun t ht => ((carrier_deriv (z:=Δ v) (d:=0) (mem_Ioi.mp ht)).continuousAt.congr
      (by filter_upwards; simp [carrier])).continuousWithinAt
  refine ContinuousOn.mul (ContinuousOn.mul ?_ (continuousOn_finsetSum _ ?_)) r
  · unfold jac
    exact (continuous_ofReal.pow 4).continuousOn.inv₀ fun _ ht =>
      pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne')
  intro j _
  apply continuousOn_const.mul
  cases b
  · exact (s _ _).mul ((leg_cont l y j).comp continuous_neg).continuousOn
  · exact ((s _ _).mul ((leg_cont k true j).comp continuous_neg).continuousOn).mul u

include eq hl in
lemma late_sum (b a : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0:ℝ) 1,
      ‖∑ r, (if b then mask a₀ r else mask a₀ a) * Past.vertex p k l q y v b t r‖ ≤ C * r 1 (-t)^8 := by
  obtain ⟨R⟩ := available p
  have g := all_legs R.ha R.j R.hb R.k one_pos hl hl
  have h : Band (mag l) (mag l) l := ⟨le_rfl,le_rfl⟩
  have i : Band (mag l) (mag l) k := ⟨eq.ge,eq.le⟩
  have c := g.pos
  cases b
  · refine ⟨costM p 1 (legCost (mag l) (mag l) R.a R.b 1),by unfold costM; positivity,fun t ht => ?_⟩
    simp only [Bool.false_eq_true,ite_false,← Finset.mul_sum,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (mask_le a₀ a)).trans
    exact (mix_ok one_pos g h ⟨neg_le_neg ht.2,neg_lt_zero.mpr ht.1⟩ p q y).cancel
  refine ⟨2*costV p 1 (legCost (mag l) (mag l) R.a R.b 1),by unfold costV;positivity,fun t ht => ?_⟩
  have u : -t ∈ Ico (-1:ℝ) 0 := ⟨neg_le_neg ht.2,neg_lt_zero.mpr ht.1⟩
  have s := Tilt.power_norm v le_rfl u.2
  have d : ‖Bulk.power (Δ v) (-t)‖ ≤ 1 := by
    rw [one_pow,one_mul] at s
    exact s.trans (pow_le_one₀ (rp one_pos u.2).le (ru one_pos u))
  have e (a : Bool) := (mul_le_of_le_one_right (norm_nonneg (mid p k (-t) a)) d).trans
    (mid_ok one_pos g i u p a)
  simp only [Fintype.sum_bool,Past.vertex,ite_true]
  apply (norm_add_le _ _).trans
  rw [two_mul,add_mul]
  apply add_le_add
  all_goals
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (mask_le _ _)).trans
    rw [norm_mul]
    exact e _
end MWZ.Branch
