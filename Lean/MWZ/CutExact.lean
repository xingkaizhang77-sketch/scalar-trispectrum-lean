module
public import MWZ.CutFold
public import MWZ.BDOrdered
/-! At equal magnitudes in each hard pair keep the exact dot product,
the two Wightman branches, and all the surfaces. -/
open Complex MeasureTheory Set Clock Clock.Bulk
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Split
open FiniteCollapsed
variable (w : Cutoffs) (p : Model) {s v : ℝ} {i j : Vec}

def rawAt (i j : Vec) (q a : Bool) (v : ℝ) :=
  triplet w p i j q a v + (pairMoment w p i j q true a v + pairMoment w p i j q false a v +
   (pairMoment w p j i q true a v + pairMoment w p j i q false a v))

def weighted (s m : ℝ) (X : Bool → ℝ → ℂ) : Data :=
  fun b a => ∑ u : Bool, amp s m b u * X a (index m u)

lemma actual (hi : 0 < mag i) (hj : 0 < mag j) (q : Bool) (hs : 0 < s) :
    stub w p s i j q = weighted s p.m (rawAt w p i j q) := by
  funext b a
  have d (x : Option Bool) : D w p s i j q x b a =
      ∑ u : Bool, amp s p.m b u * moment w (direct p i j q x) 0 (index p.m u) ![a] := by
    rw [← half_split w _ _ (direct_reg w p i j q x ![a]) hs]
    simp only [D,pack,Late.splitSigns,Late.emptySigns,Fin.cons_zero]
    exact Fintype.sum_ite_eq' a _
  have h {k l : Vec} (hl : 0 < mag l) (y : Bool) :
      H w p s k l q y b a =
      ∑ u : Bool, amp s p.m b u * pairMoment w p k l q y a (index p.m u) := by
    have e (c : Bool) := half_split (m := p.m) w 0 ![a,c] (mix_reg w p k l hl q y _) hs b
    cases a <;> simp only [H,pack,Late.split2,Matrix.cons_val_zero,pairMoment,Fintype.sum_bool,
      Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,zero_add,add_zero] <;>
      rw [e true,e false] <;> simp only [Fintype.sum_bool] <;> ring
  simp only [stub,D3,H4,Pi.add_apply,d,h hj,h hi,weighted,rawAt,triplet,Fintype.sum_bool]
  ring

def endpoint (q : Bool) (v : ℝ) : InIn.End :=
  ⟨freq p q + v, plainCoef p + 2 * multiplier p *
    pinch (Δ v) (coefficient p q true v + coefficient p q false v),gradCoef p q⟩

def volumePart (i j : Vec) (q a : Bool) (v : ℝ) :=
  I * MWZ.sign a * ((endpoint p q v).u * contact w p (mag j) q a v +
    (endpoint p q v).v * gradient w p i j q a v)

def oneSide (j : Vec) (q a : Bool) (v : ℝ) :=
  if h : 0 < mag j then sides w p h q true a v + sides w p h q false a v else 0
def edgePart (i j : Vec) (q a : Bool) (v : ℝ) :=
  I * MWZ.sign a * multiplier p * pinch (Δ v) (oneSide w p j q a v + oneSide w p i q a v)

set_option maxHeartbeats 1200000 in
theorem branch_exact (hw : w.a ≤ w.b) (hj : 0 < mag j) (eq : mag i = mag j) (q a : Bool)
    (hv : v^2 = p.m^2) :
    rawAt w p i j q a v = volumePart w p i j q a v + edgePart w p i j q a v := by
  have hi : 0 < mag i := eq.symm ▸ hj
  rw [rawAt,direct_three w p hw hj eq,
    fixed_branch w p hw hj eq _ _ _ hv,fixed_branch w p hw hj eq _ _ _ hv,
    fixed_branch w p hw hi eq.symm _ _ _ hv,fixed_branch w p hw hi eq.symm _ _ _ hv]
  rw [show contact w p (mag i) q a v = contact w p (mag j) q a v by rw [eq]]
  simp only [volumePart,edgePart,endpoint,oneSide,dite_eq_left hi,dite_eq_left hj,pinch]
  ring

def evaluated (s : ℝ) (i j : Vec) (q : Bool) :=
  weighted s p.m (volumePart w p i j q) + weighted s p.m (edgePart w p i j q)

theorem solved (hw : w.a ≤ w.b) (hj : 0 < mag j) (eq : mag i = mag j) (q : Bool)
    (hs : 0 < s) :
    stub w p s i j q = evaluated w p s i j q := by
  rw [actual w p (eq.symm ▸ hj) hj q hs]
  funext b a
  have h (u : Bool) : index p.m u ^ 2 = p.m^2 := by cases u <;> simp [index]
  simp only [evaluated,weighted,Pi.add_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [branch_exact w p hw hj eq q a (h u),mul_add]

theorem reduce_all (hw : w.a ≤ w.b) {k : Mom} (hs : 0 < s)
    (hj : 0 < mag (k 1)) (hl : 0 < mag (k 3)) (h : mag (k 0) = mag (k 1))
    (g : mag (k 2) = mag (k 3)) :
    halves w p s k = sew (evaluated w p s) k (flipAt k) +
      if mag (k 0)+mag (k 1) = mag (k 2)+mag (k 3) then tie w p s k else 0 := by
  rw [collect_all]
  simp only [sew,solved w p hw hj h _ hs,solved w p hw hl g _ hs]

set_option maxHeartbeats 800000 in
theorem appendix (ha : p.α ≠ 0) (hv : v^2 = p.m^2) :
    endpoint p true v =
    let E := AppendixA.endFromGraphs p.α p.c p.l p.m v
    ⟨E.w,plainCoef p*E.u,plainCoef p*E.v⟩ := by
  have a := ofReal_ne_zero.mpr ha
  have l := ofReal_ne_zero.mpr p.scale_pos.ne'
  have z : Δ v ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  rw [AppendixA.end_match p.α p.c p.l p.m v ha (Action.mu_pos p.principal) hv]
  simp only [endpoint,plainCoef,gradCoef,coefficient,multiplier,pinch,srcCoef,Window.charge,
    freq,Bool.false_eq_true,ite_false,ite_true,InIn.line,InIn.End.mk.injEq,ofReal_sub,ofReal_one,
    Model.BG,move,Clock.M,Clock.N]
  refine ⟨trivial,?_,?_⟩
  · rw [phase_sq]
    field_simp
    unfold ix
    ring
  · field_simp
end MWZ.Window.Split
