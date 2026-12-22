module
public import MWZ.TieDouble
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Integrate both endpoint powers at fixed final time, before taking a limit. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable {n : ℕ} {G : Weight n} {b δ : ℝ} (hb : b<0) (hd : 0<δ)
  (hg : ∀ X, Order.acceptable X G) (u : ∀ a, Uniform (G a)) (j : Fin n) (w v : ℝ) (a : Signs n)

variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q : Bool)

include hb hd hg u in
lemma charge_int (l : Vec) :
    Integrable (density b δ G j w a (fun t => ctAt v (a j) p q l (-t)))
      (Window.base (Span.past b) n) := by
  have r := Rate.outer_int hg u j w a hb hd
  refine (r.norm.mul_const ‖ctAt v (a j) p q l (-b)‖).mono'
    (r.aestronglyMeasurable.mul ((ct_meas p q (a j) v l).comp_measurable
      (measurable_pi_apply j)).aestronglyMeasurable) ?_
  filter_upwards [Span.supp b hb] with t ht
  rw [density,norm_mul]
  exact mul_le_mul_of_nonneg_left (ct_norm p q (a j) v l hb (ht j (mem_univ _))) (norm_nonneg _)

include hb hd hg u hl eq in
lemma limits :
    final b δ G j w a (residue3 p q (a j) v k l b) =
    (∑ z, allTime b δ (Split.direct p k l q z) G j w v a) +
    final b δ G j w a (fun _ => 1) * ctAt v (a j) p q l (-b) -
    final b δ G j w a (fun t => ctAt v (a j) p q l (-t)) := by
  have r := Rate.outer_int hg u j w a hb hd
  have t := triple_int hb hd hg u j w v a p hl eq q
  rw [t.2]
  simp only [final,residue3,mul_sub,mul_add,mul_one]
  erw [integral_sub (t.1.add (r.mul_const (ctAt v (a j) p q l (-b)))) (charge_int hb hd hg u j w v a p q l),
    integral_add t.1 (r.mul_const _),integral_mul_const]
  rfl

include hb hd hg u in
lemma lower (l : Vec) :
    (∑ i : Bool, Rate.coeff p (a j) i *
      final b δ G j (index p.m (!i)) a (fun t => ctAt (index p.m i) (a j) p q l (-t))) =
    ∫ x, Tilt.tilt δ G a x * Mean.plain p q (mag l) (a j) (x j)
      ∂Window.base (Span.past b) n := by
  simp only [final,← integral_const_mul]
  erw [← integral_finsetSum Finset.univ (fun i _ =>
    (charge_int hb hd hg u j (index p.m (!i)) (index p.m i) a p q l).const_mul (Rate.coeff p (a j) i))]
  apply integral_congr_ae
  filter_upwards [Span.supp b hb] with t ht
  rw [Mean.plain,Trace.directPhase,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Trace.no_heavy p (mag l) q i ((ht j (mem_univ _)).trans_lt hb)
  dsimp only at h ⊢
  rw [← h,← show MWZ.sign (a j) * ctAt (index p.m i) (a j) p q l (-(t j)) =
    I * plainCoef p * Trace.endPower (Split.freq p q) (index p.m i) (extNorm (mag l)^2) (t j)
      from charge p q (a j) _ l (t j),Order.basis,Rate.coeff,Flux.index_not,density]
  ring

def upper (p : Model) (q : Bool) (l : Vec) (b : ℝ) (i : Bool) :=
  deltaWeight p.m 1 i i * ctAt (index p.m i) true p q l (-b)

lemma upper_eq (l : Vec) (i : Bool) :
    Rate.coeff p (a j) i * ctAt (index p.m i) (a j) p q l (-b) = -upper p q l b i := by
  have t := (charge p q (a j) (index p.m i) l b).trans (charge p q true (index p.m i) l b).symm
  simp only [show MWZ.sign true=1 from rfl,one_mul] at t
  rw [Rate.coeff,upper,← t]
  ring



def remainder (p : Model) (k l : Vec) (q : Bool) (b δ : ℝ) (G : Weight n) (j : Fin n) :=
  ∑ a : Signs n, ∑ i : Bool, Rate.coeff p (a j) i *
    final b δ G j (index p.m (!i)) a (residue3 p q (a j) (index p.m i) k l b)

include hd hg u hl eq in
theorem row (W : Cutoffs) :
    (∑ z, orderedDirect p W.b δ (Split.direct p k l q z) G j) =
      remainder p k l q W.b δ G j + Tilt.first W p q (mag l) δ G j +
      ∑ i : Bool, upper p q l W.b i * OpenEnd.right W.b δ (index p.m (!i)) G j := by
  have aux (a : Signs n) (i : Bool) (x : ℂ) : Rate.coeff p (a j) i *
      (x * ctAt (index p.m i) (a j) p q l (-W.b)) = -(upper p q l W.b i * x) := by
    rw [mul_comm x,← mul_assoc,upper_eq,neg_mul]
  simp only [remainder,limits W.hb hd hg u j _ _ _ p hl eq q,mul_sub,mul_add,aux,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,lower W.hb hd hg u,
    orderedDirect,OpenEnd.right,Tilt.first,Finset.mul_sum]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2; ext; rw [Finset.sum_comm]
  have e (f : Signs n → Bool → ℂ) : (∑ i, ∑ a, f a i) = ∑ a, ∑ i, f a i := Finset.sum_comm
  rw [e]
  abel

end MWZ.Tie

