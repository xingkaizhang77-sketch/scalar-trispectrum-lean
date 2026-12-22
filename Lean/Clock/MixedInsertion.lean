module
public import Clock.PairShift
public import Clock.SoftRetardedScale
/-! The full charged mixing at a fixed outer time. First subtract the
bare component with its own copy of the same inner window. Its remainder
has a joint past and future limit, which fixes the local insertion.
The remaining bare component keeps the averaging window. -/
open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Triangle
open InIn

variable {r m : ℝ} (l p q : ℝ) (V : Vacuum r m) (d h : ℂ)

def insertion (d : ℂ) (G H : Cutoffs → Wave) (c : Cutoffs) : Wave :=
  fun x => (1-d)*G c x + limUnder SoftRetarded.endFilter (fun K => H K x - (1-d)*G K x)

def incoming :=
  insertion d (fun c => (plus l p q V.kernel c).G.f)
    (fun c => (PairFlux.rawForward l V d h c).f)

def returning :=
  insertion d (fun c => (minus l p q V.kernel c).G.f)
    (fun c => (PairFlux.rawReturn l V d h c).f)

private def swapped (L : Kernel r (Δ m)) := backward ((SoftRetarded.path 0).window 0 m) L 0

private lemma reversed (w : Window (Δ m) (ix l)) (L : Kernel r (Δ m)) (f : Wave) :
    forward w (swapped L) f = backward w L f := by
  simp only [forward,swapped,backward,density,neg_mul,neg_div,intervalIntegral.integral_neg,neg_neg]

private lemma backward_data :
    BDData r (-1) (swapped V.kernel).u (swapped V.kernel).du := by
  obtain ⟨c,h,g⟩ := V.negData
  refine ⟨-c,?_,?_⟩
  · simpa only [swapped,backward,Vacuum.kernel,neg_div,neg_mul] using h.neg
  · simpa only [swapped,backward,Vacuum.kernel,neg_div,neg_mul,mul_neg] using g.neg

private lemma at_time (G H : Cutoffs → Wave) (c : Cutoffs) (x : ℝ) (z : ℂ)
    (e : Tendsto (fun K => H K x - ((1-d)*G K x + z)) SoftRetarded.endFilter (𝓝 0)) :
    insertion d G H c x = (1-d)*G c x+z := by
  have := SoftRetarded.path_limit.neBot
  have k := e.add_const z
  rw [zero_add] at k
  have u : Tendsto (fun K => H K x-(1-d)*G K x) SoftRetarded.endFilter (𝓝 z) :=
    k.congr (fun K => by ring)
  rw [insertion,u.limUnder_eq]

private lemma ends :
    Tendsto Cutoffs.a SoftRetarded.endFilter atBot ∧
    Tendsto Cutoffs.b SoftRetarded.endFilter future :=
  ⟨tendsto_comap.mono_left inf_le_left,tendsto_comap.mono_left inf_le_right⟩

variable (hm : m ≠ 0) (hh : h*(3-Δ m-ix l)*(Δ m-ix l)=1)

include hm hh in
theorem incoming_eq (c : Cutoffs) :
    let A := plus l p q V.kernel c
    EqOn (incoming l p q V d h c) (shifted A.w A.U A.G d h) (Iio 0) := by
  intro A x hx
  have u := shiftError_zero l (-1) (by norm_num) (extNorm r) d h V.kernel
    hm (by simpa [Vacuum.kernel] using V.posData) V.negData hh x hx id ends.1 ends.2
  apply at_time d (fun k => (plus l p q V.kernel k).G.f)
    (fun k => (PairFlux.rawForward l V d h k).f) c x (-I*d*h*(A.w.P x*A.U.f x))
  simpa only [shiftError,ofReal_neg,ofReal_one,neg_neg,id_eq,PairFlux.rawForward,A,plus,
    Sample.G,Sample.U,bare,external,phaseSource,charge,Cutoffs.window,Window.solve,full,neutral,light] using! u

include hm hh in
theorem returning_eq (c : Cutoffs) :
    let A := minus l p q V.kernel c
    EqOn (returning l p q V d h c) (shifted A.w A.U A.G d h) (Iio 0) := by
  intro A x hx
  have u := shiftError_zero l 1 (by norm_num) (extNorm r) d h (swapped V.kernel)
    hm (backward_data V) V.posData hh x hx id ends.1 ends.2
  apply at_time d (fun k => (minus l p q V.kernel k).G.f)
    (fun k => (PairFlux.rawReturn l V d h k).f) c x (-I*d*h*(A.w.P x*A.U.f x))
  simpa only [shiftError,ofReal_one,id_eq,reversed,PairFlux.rawReturn,A,minus,
    Sample.G,Sample.U,bare,external,phaseSource,charge,Cutoffs.window,Window.solve,full,neutral,light] using! u
end Clock.Bulk.SK.Triangle
