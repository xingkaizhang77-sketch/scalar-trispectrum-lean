module
public import MWZ.OpenRemote
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The commutator contribution with its actual time ordering and all SK signs. No vanishing of a commutator is assumed. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable (W : Cutoffs) (hb : -1 ≤ W.b) {n : ℕ} {G : Weight n}
variable (hg : ∀ w, Order.acceptable w G) (u : ∀ a, Uniform (G a)) (j : Fin n) (w : ℝ)
  (a : Signs n) {δ : ℝ} (hδ : 0<δ)
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y : Bool)

def tailPair (b δ : ℝ) (G : Weight n) (j : Fin n) :=
  ∑ a : Signs n, ∑ i : Bool, Rate.coeff p (a j) i *
    final b δ G j (index p.m (!i)) a (edge (b:=b) p hl eq q y (a j) (index p.m i) true)

include hb hg u hδ in
theorem pair_order :
    Tendsto (fun d : ℝ × ℝ => Order.against (Sector.clip W d.2) (Tilt.tilt (d.1+δ) G) j
      (Order.act (Sector.clip W d.2) p.m (Rate.tilt true d.1 (Split.mixed p k l q y)) 0))
      scan (𝓝 (tailPair p hl eq q y W.b δ G j)) := by
  unfold Order.against tailPair
  apply tendsto_finsetSum
  intro a _
  have h (i : Bool) := (traced W hb hg u j (index p.m (!i)) a hδ p hl eq q y
    (a j) (index p.m i)).const_mul (Rate.coeff p (a j) i)
  apply (tendsto_finsetSum _ (fun i _ => h i)).congr'
  apply eventually_curry_iff.mpr
  filter_upwards [Ioo_mem_nhdsGT one_pos] with d hd
  filter_upwards with x
  let X := Sector.clip W x
  have m (i : Bool) := Rate.box_int hg u j (index p.m (!i)) a true X (add_pos hd.1 hδ)
      (Rate.source_int p hl eq q y (a j) (index p.m i) d true hd.1 hd.2.le)
  simp only [Rate.boxValue,← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (m i).const_mul (Rate.coeff p (a j) i))]
  apply integral_congr_ae
  filter_upwards [box_mem X] with t ht
  rw [Rate.act X p hl q y (a j) d true k ((ht j (mem_univ _)).2.trans_lt X.hb),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

def pairTime (W : Cutoffs) (k l : Vec) (e δ : ℝ) (G : Weight n) (j : Fin n) :=
  ∑ z : Bool × Bool, Order.against W (Tilt.tilt (e+δ) G) j (Rate.prior W p e true k l q (.inr z))

def pairEnd (b δ : ℝ) (G : Weight n) (j : Fin n) :=
  (∑ y : Bool, tailPair p (eq.symm ▸ hl) eq.symm q y b δ G j) + ∑ y : Bool, tailPair p hl eq q y b δ G j

include hb hg u hδ in
theorem pair_order_all :
    Tendsto (fun d : ℝ × ℝ => pairTime p q (Sector.clip W d.2) k l d.1 δ G j)
      scan (𝓝 (pairEnd p hl eq q W.b δ G j)) := by
  simp only [pairTime,pairEnd,Fintype.sum_prod_type,Fintype.sum_bool,Rate.prior]
  have hk : 0<mag k := eq.symm ▸ hl
  exact ((pair_order W hb hg u j hδ p hk eq.symm q true).add
    (pair_order W hb hg u j hδ p hk eq.symm q false)).add
    ((pair_order W hb hg u j hδ p hl eq q true).add (pair_order W hb hg u j hδ p hl eq q false))
end MWZ.OpenEnd
