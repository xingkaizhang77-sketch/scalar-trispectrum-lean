module
public import MWZ.TieSmall
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Fubini on the ordered subdomain after removing the early switch. The remote damping is still positive. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable {n : ℕ} {G : Weight n} {b δ : ℝ} (hb : b<0) (hd : 0<δ)
  (hg : ∀ X, Order.acceptable X G) (u : ∀ a, Uniform (G a)) (j : Fin n) (w v : ℝ) (a : Signs n)

variable {F : Weight 1} (fg : ∀ X, Order.acceptable X F) (fu : ∀ i, Uniform (F i))

def density (_b δ : ℝ) (G : Weight n) (j : Fin n) (w : ℝ) (a : Signs n) (V : Wave) (x : Times n) :=
  (Tilt.tilt δ G a x * Bulk.power (Δ w) (x j)) * V (x j)

include hb hd fg fu hg u in
lemma actual_double :
    Integrable (density b δ G j w a (interval v (a j) F b)) (Window.base (Span.past b) n) ∧
    allTime b δ F G j w v a = final b δ G j w a (interval v (a j) F b) := by
  let W := restrictTo b b hb hb
  have := Span.total W.hb
  let f := fun e => (OpenEnd.earlier j).indicator (two e δ F G j w v a)
  have m : AEStronglyMeasurable (f 0) (space W n) := by
    refine aestronglyMeasurable_of_tendsto_ae pos0
      (f:= fun e => f (if 0<e then e else 1)) ?_ (.of_forall fun x => ?_)
    · intro e
      exact ((two_int W fg fu hg u j w v a hd (by split <;> positivity)).indicator
        (earlier_ms j)).aestronglyMeasurable
    apply (two_open (F:=F) (G:=G) j w v a x δ).congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    rw [ite_eq_left (mem_Ioi.mp he)]
  have i : Integrable (f 0) (space W n) :=
    (major_int W fg fu hg u j w v a hd).norm.mono' m (ordered_bound W j w v a hd le_rfl)
  have h : (fun x => ∫ y, f 0 (x,y) ∂Window.base (Span.past b) 1) =
      density b δ G j w a (interval v (a j) F b) := by
    funext x
    rw [density,interval,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    by_cases z : x j < y 0 <;>
      simp [f,OpenEnd.earlier,indicator,z,OpenEnd.two,OpenEnd.one,Tilt.off,Spectrum.raw]
  rw [← h]
  refine ⟨i.integral_prod_left,?_⟩
  unfold final
  change (∫ z, f 0 z ∂space W n) = ∫ x, density b δ G j w a (interval v (a j) F b) x
    ∂Window.base (Span.past b) n
  rw [← h]
  exact integral_prod _ i



variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q : Bool)
include hb hd hg u hl eq in
lemma triple_int :
    Integrable (density b δ G j w a (triple p q (a j) v k l b)) (Window.base (Span.past b) n) ∧
    (∑ z : Option Bool, allTime b δ (Split.direct p k l q z) G j w v a) =
      final b δ G j w a (triple p q (a j) v k l b) := by
  have r (z : Option Bool) := actual_double hb hd hg u j w v a
    (fun X => direct_reg X p k l q z) (direct_growth p hl (eq.symm ▸ hl) q z)
  constructor
  · simp only [show density b δ G j w a (triple p q (a j) v k l b) =
        (fun x => ∑ z, density b δ G j w a (interval v (a j) (Split.direct p k l q z) b) x) by
        funext t; simp only [density,triple,Finset.mul_sum]]
    exact integrable_finsetSum _ fun z _ => (r z).1
  simp_rw [fun z => (r z).2]
  simp only [final,triple,Finset.mul_sum]
  exact (integral_finsetSum _ fun z _ => (r z).1).symm



end MWZ.Tie

