module
public import MWZ.PastRight
/-! The direct terms can be scaled independently of the two-time
terms. Both SK signs are needed for the late counterterm to cancel. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Past
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving
variable (p : Model) {k l : Vec} (hk : 0<mag k) (hl : 0<mag l) (q u : Bool)

include hl in
lemma read_three (eq : mag k = mag l) (hz : k+l=0) (v : ℝ) :
    ∃ z, Reads (fun w => ∑ x : Option Bool, Order.rightValue w p k l q v (.inl x)) z := by
  have a (b : Bool) := (((read_contact p (mag l) q b v hl).scale (plainCoef p)).add
    ((read_grad p (mag l) q b v hl).scale (gradCoef p q))).scale (Moving.phase b)
  refine ⟨_,reads_window ((a true).add (a false)) ?_⟩
  intro w hw
  have g : (∑ x : Option Bool, Order.rightValue w p k l q v (.inl x)) =
      triplet w p k l q true v + triplet w p k l q false v := by
    simp only [Fintype.sum_option,Order.rightValue,
      show ∀ f : Signs 1 → ℂ, (∑ a, f a) = ∑ b : Bool, f ![b] from
        by intro f;rw [Late.splitSigns];simp only [Late.emptySigns];rfl,Fintype.sum_bool,triplet]
    abel
  rw [g,direct_three w p hw hl eq,direct_three w p hw hl eq]
  have d : scalar k l = -mag l^2 := by
    rw [eq_neg_of_add_eq_zero_left hz,mag_square];simp [scalar,Finset.sum_neg_distrib]
  simp only [gradient,d,Moving.grad,Dyson.leg,Bulk.external,light,ofReal_neg,ofReal_pow,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Moving.phase,MWZ.sign,
    Bool.false_eq_true,ite_true,ite_false]
  ring

def directPart (k l : Vec) (e : ℝ) :=
  ∑ x : Option Bool, moment p q u k l simple e (.inl x)

include hk hl in
theorem direct_limit (eq : mag k = mag l) (hz : k+l=0) :
    ∃ z, Tendsto (directPart p q u k l) pos0 (𝓝 z) := by
  let v := index p.m (!u)
  obtain ⟨z,b⟩ := read_three p hl (!q) eq hz v
  obtain ⟨L,h,w⟩ := (Matches.sum
    (A := fun x w => Order.rightValue w p k l (!q) v (.inl x))
    (B := fun x => rightEnd p k l (!q) v (.inl x))
    (fun x => match_tag p hk hl (!q) v (.inl x))).read b
  have a := comparison p hk hl q u
  refine ⟨z, unweight (G := fun e => ∑ x : Option Bool, moment p q u k l damping e (.inl x)) ?_ ?_⟩
  · intro t ht
    simp only [directPart,Finset.mul_sum]
    exact HasDerivAt.fun_sum (fun x _ => (a (.inl x)).2 t ht)
  · apply w.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    exact tendsto_nhds_unique (h e he) (tendsto_finsetSum _ (fun x _ => (a (.inl x)).1 e he))

theorem direct_eq (x : Option Bool) (e : ℝ) :
    Tilt.valued p q u k l e (.inl x) = moment p q u k l simple e (.inl x) := by
  unfold Tilt.valued moment
  simp only [Tilt.sumEnd,Tilt.momentValue,endAt,laplace,Tilt.signed]
  have n (t : Times 1) : Tilt.switch e t = simple e ‖t‖ := by
    have y : ‖t‖ = ‖t 0‖ := by
      apply le_antisymm _ (norm_le_pi_norm t 0)
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      fin_cases i
      exact le_rfl
    simp [Tilt.switch,Tilt.length,simple,y,neg_mul]
  simp only [n]
end MWZ.Past
