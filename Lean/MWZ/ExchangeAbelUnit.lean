module
public import MWZ.ExchangeAbelFlux
public import MWZ.ExchangeUnit
/-! The mixed line at unit momentum obeys the original differential
equation. For fixed forcing, changing the time boundaries changes the
solution by a linear combination of the two free modes. This finite
dimensional subspace is closed in the topology of pointwise convergence.
No differentiation of a pointwise limit is needed. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeAbel
open MWZ.Window Clock.Bulk.SoftRetarded

variable {k m : ℝ} (L : Bulk.Kernel k (Δ m)) (F : Bool → Wave)

def finiteLine (w : Cutoffs) (a : Bool) (x : ℝ) :=
  if a then SoftRetarded.plus L w.a w.b (F true) (F false) x
    else SoftRetarded.minus L w.a w.b (F true) (F false) x

def inner (a : Bool) (c d : ℂ) :=
  combine L.u L.v (left (-1) c L.v (F a)) (right (-1) d L.u (F a))

lemma finite_decomposition (hf : ∀ a, Reg (F a)) (w : Cutoffs) (a : Bool) :
    ∃ c d : ℂ, ∀ x : ℝ, x<0 →
      finiteLine L F w a x - inner L F a 0 0 x = c * L.u x + d * L.v x := by
  have split {f g : Wave} (h : Free k (Δ m) f g) (b : Bool) (x y : ℝ) (hx : x<0) (hy : y<0) :
      (∫ t in x..y, density f (F b) t) =
        (∫ t in x..(-1:ℝ), density f (F b) t) +
        (∫ t in (-1:ℝ)..y, density f (F b) t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (((density_cont h (hf b)).mono (negInterval hx neg_one_lt_zero)).intervalIntegrable)
      (((density_cont h (hf b)).mono (negInterval neg_one_lt_zero hy)).intervalIntegrable)).symm
  cases a
  · refine ⟨(∫ t in w.a..w.b, density L.v (F true) t) -
        (∫ t in (-1:ℝ)..w.b, density L.v (F false) t),
      -(∫ t in w.a..(-1:ℝ), density L.u (F false) t),?_⟩
    intro x hx
    simp only [finiteLine,inner,Bool.false_eq_true,ite_false,SoftRetarded.minus,combine,left,right]
    rw [split L.hv false x w.b hx w.hb,split L.hu false w.a x w.ha hx,
      intervalIntegral.integral_symm (a:=x) (b:=(-1:ℝ)),
      intervalIntegral.integral_symm (a:=x) (b:=(-1:ℝ))]
    ring
  · refine ⟨∫ t in w.a..(-1:ℝ), density L.v (F true) t,
      (∫ t in (-1:ℝ)..w.b, density L.u (F true) t) -
        (∫ t in w.a..w.b, density L.u (F false) t),?_⟩
    intro x hx
    simp only [finiteLine,inner,ite_true,SoftRetarded.plus,combine,left,right]
    rw [split L.hv true w.a x w.ha hx,split L.hu true x w.b hx w.hb]
    ring

lemma closed_solution (hf : ∀ a, Reg (F a)) (a : Bool) {U : Wave}
    (u : ∀ x : ℝ, x<0 → Tendsto (fun w => finiteLine L F w a x) endFilter (𝓝 (U x))) :
    ∃ c d : ℂ, ∀ x : ℝ, x<0 → U x = inner L F a c d x := by
  let R : Wave → Iio (0:ℝ) → ℂ := fun f x => f x
  let V := Submodule.span ℂ ({R L.u, R L.v} : Set (Iio (0:ℝ) → ℂ))
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (by simp)
  have := path_limit.neBot
  have lim : Tendsto (fun w => R (finiteLine L F w a - inner L F a 0 0))
      endFilter (𝓝 (R (U - inner L F a 0 0))) :=
    tendsto_pi_nhds.mpr fun x => (u x x.2).sub_const _
  have h : R (U - inner L F a 0 0) ∈ V := by
    apply V.isClosed_of_finiteDimensional.mem_of_tendsto lim
    refine .of_forall fun w => ?_
    obtain ⟨c,d,b⟩ := finite_decomposition L F hf w a
    exact Submodule.mem_span_pair.mpr ⟨c,d,funext fun x => (b x x.2).symm⟩
  obtain ⟨c,d,e⟩ := Submodule.mem_span_pair.mp h
  refine ⟨c,d,fun x hx => ?_⟩
  have l : c*L.u x + d*L.v x = U x - inner L F a 0 0 x := congrFun e ⟨x,hx⟩
  simp only [inner,combine,left,right] at l ⊢
  linear_combination -l

lemma unit_equation (hf : ∀ a, Reg (F a)) (a : Bool) {U : Wave}
    (u : ∀ x : ℝ, x<0 → Tendsto (fun w => finiteLine L F w a x) endFilter (𝓝 (U x))) :
    ∃ V, Equation k (Δ m) U V (F a) := by
  obtain ⟨c,d,e⟩ := closed_solution L F hf a u
  have h := convolution neg_one_lt_zero neg_one_lt_zero L.hu L.hv L.wr (hf a) c d
  refine ⟨combine L.du L.dv (left (-1) c L.v (F a)) (right (-1) d L.u (F a)),?_,?_⟩
  · intro x hx
    exact (h x hx).1.congr_of_eventuallyEq
      ((eventually_lt_nhds hx).mono fun y hy => e y hy)
  · intro x hx
    rw [e x hx]
    exact (h x hx).2

theorem unitDE {p : Model} {P : Bool → Wave} (hp : External.Physical p P)
    (ha : p.α ≠ 0) (a : Bool) :
    ∃ V : Wave, Equation 1 (Δ p.m)
      (fun x => P a x - localTerm (-p.l) p.m I (extNorm 1) x) V
      (External.both p 1 a - forcing 1 (-p.l) p.m I (extNorm 1)) := by
  obtain ⟨W,h⟩ := unit_equation (ExchangeReference.unitVac p).kernel (External.both p 1)
    (fun _ => source_reg _ _ _ _) a (U:=P a)
    (fun _ hx => ExchangeReference.ordered_unit hp ha a hx)
  let A := SoftRetarded.particular 1 (-p.l) p.m I (extNorm 1)
  refine ⟨fun x => W x - A.v x,?_,?_⟩
  · exact fun x hx => (h.first x hx).sub (A.first x hx)
  · intro x hx
    apply ((h.second x hx).sub (A.second x hx)).congr_deriv
    simp only [Pi.sub_apply,show A.f = localTerm (-p.l) p.m I (extNorm 1) from rfl,ofReal_one]
    ring
end MWZ.ExchangeAbel
