module
public import MWZ.BoxHard
/-! The second C contraction has a hard propagator with momentum p+k.
There is one bound for both time orderings, including their diagonal. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Boxes
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Attach
variable {w : Cutoffs} {p : Model} {K : Mom} {n : ℕ}

lemma uniform_mode (w : Cutoffs) (p : Model) {r : ℝ} (hr : 0<r) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ s in 𝓝 r, ∀ t ∈ (Dyson.conformal w).domain,
      ‖BD.Schlafli.mode s p.m t‖ ≤ C := by
  let S := Icc (r/2) (2*r) ×ˢ (Dyson.conformal w).domain
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  let P := Bulk.power (3/2)
  have g : Bulk.Reg P := fun t ht => (power_deriv _ t ht).continuousAt.continuousWithinAt
  have f : Bulk.Reg (BD.Schlafli.mode 1 p.m) := fun t ht =>
    ((BD.Schlafli.free (by norm_num) (Action.mu_pos p.principal).ne').d t ht).continuousAt.continuousWithinAt
  have h : MapsTo Prod.snd S (Iio 0) := fun _ hx => (Dyson.conformal w).negative _ hx.2
  have d : MapsTo (fun x : ℝ × ℝ => x.1*x.2) S (Iio 0) :=
    fun x hx => mul_neg_of_pos_of_neg ((half_pos hr).trans_le hx.1.1) (h hx)
  have a : ContinuousOn (fun x : ℝ × ℝ => x.1*x.2) S := (continuous_fst.mul continuous_snd).continuousOn
  have nz (x : ℝ × ℝ) (hx : x ∈ S) : P (x.1*x.2) ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (neg_pos.mpr (d hx)).ne'))
  have v : ContinuousOn (fun x : ℝ × ℝ => BD.Schlafli.mode x.1 p.m x.2) S := by
    apply ((g.comp continuous_snd.continuousOn h).mul ((f.comp a d).div (g.comp a d) nz)).congr
    intro x hx
    have q := nz x hx
    change BD.Schlafli.mode x.1 p.m x.2 = P x.2 * (BD.Schlafli.mode 1 p.m (x.1*x.2)/P (x.1*x.2))
    unfold P at *
    rw [BD.Schlafli.mode,BD.Schlafli.mode,neg_mul,neg_one_mul,mul_div_cancel_left₀ _ q]
  obtain ⟨c,he⟩ := hc.exists_bound_of_continuousOn v
  refine ⟨max c 0,le_max_right _ _,?_⟩
  filter_upwards [Icc_mem_nhds (show r/2<r by linarith) (show r<2*r by linarith)] with s hs
  exact fun t ht => (he (s,t) ⟨hs,ht⟩).trans (le_max_left _ _)

lemma moving_bound (p : Model) {j : Vec} (hj : 0<mag j) (a : Signs n) (i l : Fin n) :
    Bound w (fun t k => prop p (j+ray k) a t i l) := by
  obtain ⟨C,hc,h⟩ := uniform_mode w p hj
  refine ⟨C*C,mul_nonneg hc hc,?_⟩
  filter_upwards [(shifted j).eventually h,(shifted j).eventually (lt_mem_nhds hj)] with k hk hk'
  refine ⟨massive p hk' a i l,?_⟩
  intro t ht
  have y := mul_le_mul (hk _ (ht i (mem_univ _))) (hk _ (ht l (mem_univ _))) (norm_nonneg _) hc
  simp only [prop,Dline,heavy_eq]
  cases a i <;> cases a l <;> cases decide (t l < t i) <;>
    simpa only [QFT.InIn.propagator,ite_true,Bool.false_eq_true,ite_false,norm_mul,norm_conj] using y

lemma right (hj : 0<mag (K 1)) (hi : 0<mag (K 0)) (d : Bool) (a : Signs 3) :
    Bound w (fun t k => rightC p (Attach.route K k) true d a t) :=
  ((fixed (cHard (K := K) (p := p) d a)).mul (moving_bound p hi a 0 1)).mul
    (fixed (massive p hj a 1 2))
end MWZ.Boxes
