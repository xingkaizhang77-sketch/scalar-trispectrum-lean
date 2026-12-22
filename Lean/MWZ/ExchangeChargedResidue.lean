module
public import MWZ.ExchangeChargedLine
/-! An error of order |t|⁻¹ in the source needs no phase expansion.
Its primitive and the paired Green tail converge absolutely. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.ExchangeAbel MWZ.ExchangeCarrier MWZ.Spectrum MWZ.External MWZ.Window
variable {p : Model} {P : Bool → Wave} {a : Bool} {C B : ℝ} {U V F : ℝ → Wave}
    {k f : Wave} {D : ℂ}

def decayed (U F : ℝ → Wave) (q t : ℝ) := U q t * ((t:ℂ)*F q t)
lemma Moving.decay (g : Moving U C) (d : Residue F B) : Moving (decayed U F) (C*B) := by
  have b : 0≤B := by simpa using ((norm_nonneg _).trans
    (by simpa using d.small 0 (-1) le_rfl : ‖F 0 (-1)‖ ≤ B))
  constructor
  · intro q
    refine ⟨(g.size q).cont.mul (continuous_ofReal.continuousOn.mul (d.regular q)),
      mul_nonneg (g.size q).pos b,?_⟩
    intro t ht
    rw [decayed,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_neg (neg ht),mul_comm (-t)]
    exact (mul_le_mul ((g.size q).bound t ht) (d.small q t ht) (by
      have t := neg_pos.mpr (neg ht);positivity)
      ((norm_nonneg _).trans ((g.size q).bound t ht))).trans_eq (by ring)
  intro t ht
  exact (g.point t ht).mul ((d.point t ht).const_mul _)

lemma residual_density (U F : ℝ → Wave) (q : ℝ) {t : ℝ} (ht : t<0) :
    density (U q) (F q) t = entry 1 (-2) 0 (decayed U F q) t := by
  have n := ofReal_ne_zero.mpr ht.ne
  have b : Bulk.power (-2) t = ((t:ℂ)^2)⁻¹ := by rw [Bulk.power,cpow_neg]; simp
  simp [density,ExchangeAbel.entry,pw,decayed,b]
  field_simp

lemma primordial (g : Moving U C) (d : Residue F B) :
    Takes U F ∧ ∀ q t, t≤ -1 → primi (U q) (F q) t = past 1 (-2) 0 (decayed U F q) t := by
  have m (q t) (ht : t≤ -1) :
      IntegrableOn (fun y => density (U q) (F q) y) (Iic t) := by
    have j := ((power_tail (by norm_num : (-7/2:ℝ)< -1)).mono_set
      (Iic_subset_Iic.mpr ht)).const_mul (C*B)
    apply j.mono'
    · exact ((((g.size q).cont.mul (d.regular q)).div (continuous_ofReal.pow _).continuousOn
        (fun _ h => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp h).ne))).mono
          (Iic_subset_Iio.mpr (neg ht))).aestronglyMeasurable measurableSet_Iic
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    have l := (mem_Iic.mp hy).trans ht
    rw [residual_density U F q (neg l)]
    exact low_cap ((g.decay d).size q) le_rfl (by norm_num) le_rfl l
  have h (q t) (ht : t≤ -1) : Tendsto (weighted (U q) (F q) t)
      pos0 (𝓝 (past 1 (-2) 0 (decayed U F q) t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun e => ((show Continuous (fun y : ℝ => damping e |y|) by
        unfold damping;fun_prop).aestronglyMeasurable.mul (m q t ht).aestronglyMeasurable))
      ?_ (m q t ht).norm ?_
    · filter_upwards [self_mem_nhdsWithin] with e he
      filter_upwards with y
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (Span.contraction (mem_Ioi.mp he).le (abs_nonneg _))
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    have n := neg ((mem_Iic.mp hy).trans ht)
    rw [← residual_density U F q n]
    have c : Continuous (fun e : ℝ => damping e |y| * density (U q) (F q) y) := by
      unfold damping;fun_prop
    simpa [damping] using c.continuousAt.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  refine ⟨⟨?_,fun q t ht => by rw [primi,(h q t ht).limUnder_eq]; exact h q t ht,?_⟩,
    fun q t ht => (h q t ht).limUnder_eq⟩
  · intro q t ht e he
    apply (m q t ht).norm.mono'
    · exact ((show Continuous (fun y : ℝ => damping e |y|) by unfold damping;fun_prop).aestronglyMeasurable.mul (m q t ht).aestronglyMeasurable)
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Span.contraction he.le (abs_nonneg _))
  simp only [primi,(h _ (-1) le_rfl).limUnder_eq]
  exact base_limit (j:=fun _ => 0) le_rfl (by norm_num) le_rfl
    (.of_forall (g.decay d).size) (.of_forall fun _ => le_rfl) tendsto_const_nhds (g.decay d).point

lemma unforced (hp : Physical p P) (a : Bool) (u : Moving U C) (v : Moving V B)
    (h : Phase f) : Fits p P a (fun q t => exp (f q*t) * (U q t * past 1 (-2) 0 (V q) t)) := by
  have lift {W : ℝ → Wave} {l k : ℝ} (s : Moving W l) (j : l≤k) : Moving W k := by
    refine ⟨fun q => ⟨(s.size q).cont,(s.size q).pos.trans j,?_⟩,s.point⟩
    intro t ht
    exact ((s.size q).bound t ht).trans (mul_le_mul_of_nonneg_right j
      (Real.rpow_nonneg (neg_pos.mpr (neg ht)).le _))
  exact low_monomial hp a (lift u (le_max_left _ B)) (lift v (le_max_right C _))
    h (w:=fun _ => 0) ⟨fun _ => rfl,tendsto_const_nhds⟩ (by norm_num) le_rfl

theorem Source.of_residue (hp : Physical p P) (a : Bool) (g : Ready U V k D C)
    (h : Phase f) (res : Residue F B) : Source p P a U V f F := by
  obtain ⟨l,l'⟩ := primordial g.left res
  obtain ⟨r,r'⟩ := primordial g.right res
  refine ⟨l,r,((unforced hp a g.left (g.right.decay res) h).minus
    (unforced hp a g.right (g.left.decay res) h)).equal ?_⟩
  intro q x hx
  rw [Wedge,l' q x hx,r' q x hx,mul_sub]

lemma Takes.equal {G : ℝ → Wave} (s : Takes U F) (a : ∀ q x, x<0 → F q x = G q x) :
    Takes U G ∧ ∀ q x, x≤ -1 → primi (U q) (G q) x = primi (U q) (F q) x := by
  have r (q x) (hx : x≤ -1) (e : ℝ) :
      (fun y => damping e |y| * density (U q) (F q) y) =ᵐ[volume.restrict (Iic x)]
      (fun y => damping e |y| * density (U q) (G q) y) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    rw [density,density,a q y (neg ((mem_Iic.mp hy).trans hx))]
  have i (q x) (hx : x≤ -1) : weighted (U q) (F q) x = weighted (U q) (G q) x :=
    funext fun e => integral_congr_ae (r q x hx e)
  refine ⟨⟨fun q x hx e he => (s.int q x hx e he).congr (r q x hx e),?_,?_⟩,
    fun q x hx => by rw [primi,primi,i q x hx]⟩
  · intro q x hx
    rw [primi,← i q x hx]
    exact s.release _ _ hx
  simpa only [primi,i _ (-1) le_rfl] using s.moves

lemma Source.equal {G : ℝ → Wave} (s : Source p P a U V f F)
    (b : ∀ q x, x<0 → F q x = G q x) : Source p P a U V f G := by
  obtain ⟨l,l'⟩ := s.left.equal b
  obtain ⟨r,r'⟩ := s.right.equal b
  refine ⟨l,r,s.retarded.equal ?_⟩
  intro q x hx
  rw [Wedge,Wedge,l' q x hx,r' q x hx]

end MWZ.ExchangeCharged
