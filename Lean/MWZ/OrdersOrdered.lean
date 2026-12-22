module
public import MWZ.OrdersWedge
public import MWZ.GeneralOrderMoving
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Sector
open MWZ.Spectrum MWZ.Window Ordered

variable {h : ℝ} (p : Model) (n : ℕ) (u : Bool)
open MWZ.Central (pulled integrated endAt truncated regularValue)

lemma strip_zero (hh : 0<h) :
    Vanishing (fun b e => ∫ t in strip h b, pulled p n u h e t ∂planeMeasure) := by
  let l : ℂ := (Central.right p u:ℂ) - Central.left p u
  have a := rest_zero (endAt p u) n (by simp : (-I).re=0) (by simp) hh
  have b := rest_zero (endAt p u) n (by simp : I.re=0) I_ne_zero hh
  apply vanish_congr (vanish_mul (vanish_add a (vanish_mul b (tendsto_const_nhds (x:=-1))))
    (tendsto_const_nhds (x:=l)))
  filter_upwards with r
  filter_upwards [self_mem_nhdsWithin] with e he
  have d := ae_restrict_of_ae (s:=strip h r) (Central.integrand p n u hh e)
  have f := (rest_integral (endAt p u) n (show 0<(tilt (-I) e).re by
    simpa [tilt] using mem_Ioi.mp he) hh.le).1
  have g := (rest_integral (endAt p u) n (show 0<(tilt I e).re by
    simpa [tilt] using mem_Ioi.mp he) hh.le).1
  rw [integral_congr_ae d, integral_const_mul,integral_sub f.integrableOn g.integrableOn,
    neg_one_mul,←sub_eq_add_neg]

def twoTimes (h : ℝ) : Field := fun e => window h (pulled p n u h e)

lemma one (hh : 0<h) (lh : h≤1) :
    Proven (twoTimes p n u h) (regularValue p n u h) := by
  have all (e : ℝ) (he : 0<e) : Integrable (pulled p n u h e) planeMeasure ∧
      (∫ t, pulled p n u h e t ∂planeMeasure) = integrated p n u h e := by
    obtain ⟨f,a⟩ := rest_integral (endAt p u) n (show 0<(tilt (-I) e).re by simpa [tilt]) hh.le
    obtain ⟨g,b⟩ := rest_integral (endAt p u) n (show 0<(tilt I e).re by simpa [tilt]) hh.le
    have d := Central.integrand p n u hh e
    refine ⟨((f.sub g).const_mul _).congr d.symm,?_⟩
    rw [integral_congr_ae d,integral_const_mul,integral_sub f g,a,b,Central.calculated p n u hh he]
    rfl
  have earlier (r e : ℝ) (he : 0<e) : Tendsto (fun T => twoTimes p n u h e (T,r)) atBot
      (𝓝 (integrated p n u h e -
      (∫ t in strip h (-r), pulled p n u h e t ∂planeMeasure))) := by
    rw [← (all e he).2]
    exact past_window r hh lh (all e he).1
  have g := (Central.exact_ratio p n u hh).1
  refine prove (g:=integrated p n u h) ?_ g ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with e he
    rw [← (all e he).2]
    exact ends_window hh lh (all e he).1
  · obtain ⟨A,r,v⟩ := strip_zero p n u hh
    refine ⟨fun b => regularValue p n u h - A (-b),?_,?_⟩
    · simpa using (tendsto_const_nhds (x:=regularValue p n u h)).sub (r.comp neg_of_future)
    filter_upwards [neg_of_future.eventually v] with b hb
    apply (g.sub hb).congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (earlier b e he).limUnder_eq.symm
  filter_upwards with b
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [past,(earlier b e he).limUnder_eq]
  exact earlier b e he

lemma diagonal_eq (h e r : ℝ) : twoTimes p n u h e (diagonal r) = truncated p n u h e r := by
  simp only [twoTimes,window,domain,diagonal,neg_neg,Central.truncated,Central.squareCut]

lemma bar {F : Field} {x : ℂ} (j : Proven F x) :
    Proven (fun e w => conj (F e w)) (conj x) :=
  j.bin j (h:=fun a _ => conj a) (by fun_prop)

open GeneralOrder (scaleRatio)
def live (K : Mom) (n : ℕ) : Field := fun e W =>
  GeneralOrder.pack K (fun u => twoTimes p n u (scaleRatio K) e W)
def reference (K : Mom) (n : ℕ) : Field := fun e W =>
  Central.pack K (fun u => twoTimes p n u (Central.ratio K) e W)

theorem actual (K : Mom) (hh : 0<scaleRatio K) (lh : scaleRatio K≤1) :
    Proven (live p K n) (GeneralOrder.evaluated p K n) ∧
    (∀ e r, live p K n e (diagonal r)=GeneralOrder.observed p K n e r) ∧
    Twice pos0 pos0 (GeneralOrder.observed p K n) (GeneralOrder.evaluated p K n) := by
  have l (u : Bool) := one p n u hh lh
  have t : Proven (live p K n) (GeneralOrder.evaluated p K n) := by
    unfold live
    simp only [GeneralOrder.evaluated, GeneralOrder.pack,Central.plusConjugate,Fintype.sum_bool]
    exact (((l true).add (bar (l true))).add ((l false).add (bar (l false)))).scale _
  have g (e r) : live p K n e (diagonal r) = GeneralOrder.observed p K n e r := by
    simp only [live,GeneralOrder.observed,diagonal_eq]
  exact ⟨t,g,by simpa only [g] using t.linked⟩

theorem limit (K : Mom) (hh : 0<Central.ratio K) (lh : Central.ratio K≤1) :
    Proven (reference p K n) (Central.tailValue p K n) ∧
    (∀ e r, reference p K n e (diagonal r)=Central.orderedPart p K n e r) ∧
    Twice pos0 pos0 (Central.orderedPart p K n) (Central.tailValue p K n) := by
  have l (u : Bool) := one p n u hh lh
  have t : Proven (reference p K n) (Central.tailValue p K n) := by
    unfold reference
    simp only [Central.tailValue,Central.pack,Central.plusConjugate,Fintype.sum_bool]
    exact (((l true).add (bar (l true))).add ((l false).add (bar (l false)))).scale _
  have g (e r) : reference p K n e (diagonal r) = Central.orderedPart p K n e r := by
    simp only [reference,Central.orderedPart,diagonal_eq]
  exact ⟨t,g,by simpa only [g] using t.linked⟩

end MWZ.Orders.Sector
