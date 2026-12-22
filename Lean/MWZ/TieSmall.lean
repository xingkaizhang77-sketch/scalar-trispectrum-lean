module
public import MWZ.TieThree
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The remainder of the three direct vertices tends to zero with an integrable bound, after subtracting the powers at both ends. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q a : Bool) (v : ℝ)
  {b c t : ℝ} (hb : b<0)

lemma ct_norm (l : Vec) (hc : c<0) (g : t≤c) :
    ‖ctAt v a p q l (-t)‖ ≤ ‖ctAt v a p q l (-c)‖ := by
  have ht := g.trans_lt hc
  simp only [ctAt,norm_mul,norm_div,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht),
    norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr hc)]
  gcongr _ * (_ * (?_ / _))
  exact Real.rpow_le_rpow_of_nonpos (neg_pos.mpr hc) (neg_le_neg g) (by norm_num [Clock.s,ix])

include hl eq in
lemma remote_bound {d : ℝ} (hd : 0<d) (hc : c<0) :
    ∃ M : ℝ, 0≤M ∧ ∀ t, t≤c → Rate.weight d t true * ‖residue3 p q a v k l c t‖ ≤ M := by
  choose A i using fun z => interval_bound (fun w => direct_reg w p k l q z)
    (direct_growth p hl (eq.symm ▸ hl) q z) v a hc hd
  let C := ‖ctAt v a p q l (-c)‖
  refine ⟨|∑ z, A z|+C+C,by unfold C; positivity,fun t ht => ?_⟩
  have u := (Rate.weights hd t true).1.le
  have j := (Rate.weights hd t true).2
  have r : Rate.weight d t true * ‖triple p q a v k l c t‖ ≤ |∑ z, A z| := by
    apply le_trans _ (le_abs_self _)
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) u).trans
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => i z t
  rw [residue3]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) u).trans
  rw [mul_add]
  refine add_le_add ?_ ((mul_le_of_le_one_left (norm_nonneg _) j).trans (ct_norm p q a v l hc ht))
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) u).trans
  rw [mul_add]
  exact add_le_add r (mul_le_of_le_one_left (norm_nonneg _) j)

def sub3 (k l : Vec) (z : ℝ × ℝ) :=
  MWZ.sign a * (I * (plainCoef p * Trace.contactRem p l q a v z +
    gradCoef p q * Trace.gradRem p k l q a v z))

lemma small3 (k l : Vec) (hv : v≠0) : Tendsto (sub3 p q a v k l) Trace.two (𝓝 0) := by
  unfold sub3
  simpa only [mul_zero,zero_add] using (((Trace.contact_zero p l q a hv).const_mul
    (plainCoef p)).add ((Trace.grad_zero p k l q a hv).const_mul
      (gradCoef p q)) |>.const_mul I |>.const_mul (MWZ.sign a))

include hl eq in
lemma residue_small (hv : v≠0) : Small (residue3 p q a v k l) := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact res_meas p hl eq q a v hx
  · intro t ht x hx r
    apply ((small3 p q a v k l hv).comp ((Mean.towards ht).prodMk (Mean.towards hx))).congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (residue_eq p hl eq q a v (mul_neg_of_pos_of_neg hh hx)
      (mul_le_mul_of_nonneg_left r (mem_Ioi.mp hh).le)).symm
  intro d hd
  have g := (small3 p q a v k l hv).norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1))
  obtain ⟨s,i,r,j,m⟩ := mem_prod_iff.mp g
  obtain ⟨x,hx,vx⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp i
  obtain ⟨c,hc,h⟩ := exists_between hx
  obtain ⟨M,u,y⟩ := remote_bound p hl eq q a v hd h
  refine ⟨M+1,?_⟩
  filter_upwards [Ioo_mem_nhdsLT h,j] with b hb hb'
  intro t ht
  have R (t : ℝ) (ht : t≤b) (hc' : c≤t) : Rate.weight d t true * ‖residue3 p q a v k l b t‖ ≤ 1 := by
    apply (mul_le_of_le_one_left (norm_nonneg _) (Rate.weights hd t true).2).trans
    rw [residue_eq p hl eq q a v hb.2 ht]
    exact le_of_lt (m (show (t,b) ∈ s ×ˢ r from ⟨vx ⟨hc.trans_le hc',ht.trans_lt hb.2⟩,hb'⟩))
  rcases le_total c t with h'|h'
  · exact (R t ht h').trans (le_add_of_nonneg_left u)
  rw [add_three p hl eq q a v hb.2 h' hb.1.le]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Rate.weights hd t true).1.le).trans
  rw [mul_add]
  apply add_le_add (y t h')
  refine le_trans ?_ (R c hb.1.le le_rfl)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp only [Rate.weight,ite_true,abs_of_neg h,abs_of_neg (h'.trans_lt h),Real.exp_le_exp,
    neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (neg_le_neg h') hd.le




end MWZ.Tie

