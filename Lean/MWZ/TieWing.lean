module
public import MWZ.TieMeasure
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The infinitely early mixing vertex is still present in the ordered kernel. The common final surface and the remote insertion move to zero together. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe

variable {β : ℝ} {f g : Wave} (A : Early β f) {b c : ℝ}
lemma wing_none (g : Wave) (hc : -1≤c) :
    OpenEnd.endpoint A g true b c =
    ∫ z in Ioc (0:ℝ) 1, (strip b c true).indicator (fun t => A.tailLimit 1 * g t) z := by
  have B : Ioc (0:ℝ) 1 = Iic 1 ∩ Ioi 0 := by ext; simp [and_comm]
  rw [OpenEnd.endpoint,B,← Measure.restrict_restrict measurableSet_Iic,← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards with z
  by_cases t : z ∈ Iic (1:ℝ)
  · rw [indicator_of_mem t]
    simp [indicator,Early.tailLimit,max_eq_right (mem_Iic.mp t)]
  have j : z ∉ strip b c true := by
    simp [strip,Rate.low]
    intro _
    linarith [lt_of_not_ge (mt mem_Iic.mpr t)]
  rw [indicator_of_notMem t,indicator_of_notMem j]

include A in
lemma wing_limit (L : Later β g) (hc : c<0) (b : ℝ) :
    Tendsto (fun h => OpenEnd.endpoint A g true (h*b) (h*c)) pos0 (𝓝 0) := by
  let F := fun h => (strip (h*b) (h*c) true).indicator (fun t => A.tailLimit 1 * g t)
  have i := (L.small.const_mul (A.tailLimit 1))
  have k : Tendsto (fun h => ∫ z in Ioc (0:ℝ) 1, F h z) pos0 (𝓝 (∫ _ in Ioc (0:ℝ) 1, (0:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun _ => (i.indicator (strip_ms _ _ _)).aestronglyMeasurable)
      (.of_forall fun _ => .of_forall fun _ => norm_indicator_le_norm_self _ _) i.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [(Mean.towards hc).eventually (Ioo_mem_nhdsLT (neg_lt_zero.mpr hz.1))] with h hh
    have j : z ∉ strip (h*b) (h*c) true := by simp [strip,Rate.low,not_lt.mpr hh.1.le]
    exact (indicator_of_notMem j _).symm
  rw [integral_zero] at k
  apply k.congr'
  filter_upwards [(Mean.towards hc).eventually (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0))] with h hh
  exact (wing_none A g hh.1.le).symm

variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)
variable {b c : ℝ}

include hl eq in
lemma corner_vanish (hc : c<0) (b : ℝ) :
    Tendsto (fun h => ∫ t, corner p q y a₀ v true k l 0 (h*b) (h*c) t ∂Rate.space)
      pos0 (𝓝 0) := by
  let V := arm p q y a₀ v k l 1
  have i : Integrable V Rate.space := Rate.pure p hl eq q y a₀ v one_pos
  have z (t : Times 2) : arm p q y a₀ v k l 0 t = Complex.exp ↑‖t‖ * V t := by
    simp [V,OpenEnd.arm,Past.simple,← mul_assoc,← Complex.exp_add]
  rw [show (0:ℂ) = ∫ _t, (0:ℂ) ∂Rate.space by simp]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (i.norm.const_mul (Real.exp 2)) ?_
  · filter_upwards with h
    simp_rw [corner,show arm p q y a₀ v k l 0 = _ from funext z]
    exact (((show Continuous (fun t : Times 2 => Complex.exp ↑‖t‖) by fun_prop).aestronglyMeasurable.mul
      i.aestronglyMeasurable).indicator (gate_ms _ _ _)).indicator (Rate.free_ms _).compl
  · filter_upwards [(Mean.towards hc).eventually (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0))] with h hh
    filter_upwards [Tilt.support 2,OpenEnd.off] with t ht he
    by_cases a : t ∈ (Rate.free true)ᶜ
    · rw [corner,indicator_of_mem a]
      by_cases d : t ∈ gate (h*b) (h*c) true
      · rw [indicator_of_mem d,z,norm_mul,Complex.norm_exp,ofReal_re]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have m := OpenEnd.size ht a d he
        simp only [ite_true,abs_of_neg hh.2] at m
        exact Real.exp_le_exp.mpr (by linarith [hh.1])
      rw [indicator_of_notMem d,norm_zero]
      positivity
    rw [corner,indicator_of_notMem a,norm_zero]
    positivity
  filter_upwards [Tilt.support 2] with t ht
  apply tendsto_const_nhds.congr'
  filter_upwards [(Mean.towards hc).eventually (Ioo_mem_nhdsLT (ht 0))] with h hh
  have j : t ∉ gate (h*b) (h*c) true := by simp [OpenEnd.gate,Rate.domain,not_lt.mpr hh.1.le]
  simp [corner,indicator,j]


include hl eq in
theorem edge_vanish (hc : c<0) (b : ℝ) :
    Tendsto (fun h => edge (b:=h*b) p hl eq q y a₀ v true (h*c)) pos0 (𝓝 0) := by
  have a (i : Bool) := wing_limit (earlier_bound p q y v hl eq false i).some
    (Branch.later_bound p hl eq q y a₀ v false i) hc b
  simpa only [OpenEnd.edge,ite_true,wing,sliceEnd,zero_add] using
    ((a true).add (a false)).add (corner_vanish p hl eq q y a₀ v hc b)

include hl eq in
lemma edge_meas (hb : -1≤b) : StronglyMeasurable (edge (b:=b) p hl eq q y a₀ v true) := by
  have t := piece_limit p hl eq q y a₀ v (fixed hb) true
  refine stronglyMeasurable_of_tendsto pos0
    (f:=fun e => piece p q y a₀ v true k l (if 0<e then e else 1) b) ?_ ?_
  · intro e
    exact Rate.sliced_meas (Rate.pure p hl eq q y a₀ v (by split <;> positivity)) b true
  apply tendsto_pi_nhds.mpr
  intro c
  refine (t.limit c).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [ite_eq_left (mem_Ioi.mp he)]
  rfl

include hl eq in
lemma edge_bound {d : ℝ} (hd : 0<d) :
    ∃ M : ℝ, ∀ᶠ b in future, ∀ t, Rate.weight d t true * ‖edge (b:=b) p hl eq q y a₀ v true t‖ ≤ M := by
  have z : Path (future ×ˢ pos0) Prod.snd Prod.fst 0 :=
    OpenEnd.joint tendsto_snd (tendsto_fst.mono_right nhdsWithin_le_nhds)
  obtain ⟨M,H⟩ := (piece_limit p hl eq q y a₀ v z true).bound hd
  refine ⟨M,?_⟩
  filter_upwards [H.curry,Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with b j hb
  intro t
  exact le_of_tendsto (((piece_limit p hl eq q y a₀ v (fixed hb.1.le) true).limit t).norm.const_mul _)
    (j.mono fun _ h => h t)


end MWZ.Tie

