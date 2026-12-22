module
public import MWZ.OpenDouble
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Reassemble the same-branch commutator before taking the endpoint limit. A sign mismatch gives exactly zero. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable (W : Cutoffs) {n : ℕ} {G : Weight n} {F : Weight 1}
  (fg : ∀ X, Order.acceptable X F) (fu : ∀ a, Uniform (F a))
  (hg : ∀ X, Order.acceptable X G) (u : ∀ a, Uniform (G a)) (j : Fin n) (w v : ℝ)
  (a : Signs n) {δ : ℝ} (hδ : 0<δ)
variable (p : Model)

lemma select (m : ℝ) (V : Weight 1) (c : Bool) (t : ℝ) :
    Order.act W m V 0 c t =
    ∫ x, V ![c] x * Order.kernel m c (x 0) c t ∂Window.base (window W) 1 := by
  have i (f : Signs 1 → ℂ) : (∑ a, f a) = ∑ b : Bool, f ![b] := by
    rw [Window.Late.splitSigns]; simp only [Window.Late.emptySigns]; rfl
  rw [Order.act,i]
  cases c <;> simp [Order.kernel]

include fg hg in
lemma direct_fubini (e δ : ℝ) :
    Order.against W (Tilt.tilt (e+δ) G) j (Order.act W p.m (Rate.tilt true e F) 0) =
      ∑ a : Signs n, ∑ i : Bool, Rate.coeff p (a j) i *
        double W e δ F G j (index p.m (!i)) (index p.m i) a := by
  rw [← Rate.one]
  unfold Order.against
  apply Finset.sum_congr rfl
  intro a _
  let f := fun i => (earlier j).indicator (two e δ F G j (index p.m (!i)) (index p.m i) a)
  have h (i : Bool) : Integrable (f i)
      ((Window.base (window W) n).prod (Window.base (window W) 1)) :=
    double_int W fg hg j _ _ a e δ
  simp only [double,← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (h i).const_mul (Rate.coeff p (a j) i)),
    integral_prod _ (integrable_finsetSum _ (fun i _ => (h i).const_mul (Rate.coeff p (a j) i)))]
  apply integral_congr_ae
  filter_upwards [box_mem W] with t ht
  rw [select,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [box_mem W] with x hx
  have hn := (ht j (mem_univ _)).2.trans_lt W.hb
  have hm := (hx 0 (mem_univ _)).2.trans_lt W.hb
  by_cases H : t j < x 0
  · have he : (t,x) ∈ earlier j := H
    simp only [Order.kernel,H,and_self,ite_true,Order.jump_eq p hm hn,Order.basis,
      ← Flux.index_not,Finset.mul_sum,f,indicator_of_mem he,Rate.coeff,two,one]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Rate.tilt false e F = Tilt.tilt e F from rfl]
    ring
  have he : (t,x) ∉ earlier j := H
  simp [Order.kernel,H,f,indicator_of_notMem he]

def orderedDirect (b δ : ℝ) (F : Weight 1) (G : Weight n) (j : Fin n) :=
  ∑ a : Signs n, ∑ i : Bool, Rate.coeff p (a j) i *
    allTime b δ F G j (index p.m (!i)) (index p.m i) a

include fg fu hg u hδ in
theorem direct_order :
    Tendsto (fun d : ℝ × ℝ => Order.against (Sector.clip W d.2) (Tilt.tilt (d.1+δ) G) j
      (Order.act (Sector.clip W d.2) p.m (Rate.tilt true d.1 F) 0))
      scan (𝓝 (orderedDirect p W.b δ F G j)) := by
  simp only [direct_fubini _ fg hg,orderedDirect]
  exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun i _ =>
    ((double_limit W fg fu hg u j (index p.m (!i)) (index p.m i) a hδ).mono_left
      curry_le_prod).const_mul _
end MWZ.OpenEnd
