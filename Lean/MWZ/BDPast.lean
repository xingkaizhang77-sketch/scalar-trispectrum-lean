module
public import MWZ.BDEnvelope
/-! Measurability in the common initial time. We work with the actual
window integrals rather than postulating a measurable asymptotic error. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk QFT.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Window.Late
variable {n : ℕ} {p : Model} {k : Mom} {d D s : ℝ}

lemma move_lower {L T : ℝ} (a : L ≤ T) :
    (base (entire T) n).restrict (clip L 0 n) = base (entire L) n := by
  have e : (entire T).restrict (Icc (-L) 0) = entire L := by
    have v : Icc (-L) 0 ∩ Ico (-T) 0 = Ico (-L) 0 := by
      ext x
      exact ⟨fun h => ⟨h.1.1,h.2.2⟩, fun h => ⟨⟨h.1,h.2.le⟩,⟨(neg_le_neg a).trans h.1,h.2⟩⟩⟩
    rw [entire,restrict_withDensity measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,v]
    rfl
  unfold base clip
  rw [Measure.restrict_pi_pi]
  simp only [e]

lemma lower_meas (g : Times n → ℂ)
    (h : ∀ T : ℝ, 0 < T → Integrable g (base (entire T) n)) :
    Measurable fun L => ∫ t, g t ∂base (entire L) n := by
  let A := {z : ℝ × Times n | z.2 ∈ clip z.1 0 n}
  have a : MeasurableSet A := by
    have e : A = ⋂ i : Fin n, {z : ℝ × Times n | -z.1 ≤ z.2 i ∧ z.2 i ≤ 0} := by
      ext
      simp [A,clip,Pi.le_def,forall_and]
    rw [e]
    apply MeasurableSet.iInter
    intro i
    have u : Measurable (fun z : ℝ × Times n => -z.1) := by fun_prop
    have v : Measurable (fun z : ℝ × Times n => z.2 i) := by fun_prop
    exact (measurableSet_le u v).inter (measurableSet_le v (measurable_const (a := (0:ℝ))))
  let f := fun m : ℕ => fun L : ℝ =>
    ∫ t in clip L 0 n, g t ∂base (entire (m+1)) n
  have b (m : ℕ) : Measurable (f m) := by
    let sf : SigmaFinite (base (entire (m+1)) n) := by unfold base; infer_instance
    let H := (h (m+1) (by positivity)).aestronglyMeasurable
    have z := ((H.stronglyMeasurable_mk.comp_measurable
      (measurable_snd : Measurable (@Prod.snd ℝ (Times n)))).indicator a).integral_prod_right'
        (ν := base (entire (m+1)) n)
    have eq : f m = fun L => ∫ t, (A.indicator (H.mk g ∘ Prod.snd)) (L,t)
        ∂base (entire (m+1)) n := by
      funext L
      unfold f
      rw [← integral_indicator (clipMeas _ _ _)]
      apply integral_congr_ae
      filter_upwards [H.ae_eq_mk] with t ht
      rw [indicator,indicator,ht]
      rfl
    exact eq.symm ▸ z.measurable
  apply measurable_of_tendsto_metrizable b
  apply tendsto_pi_nhds.mpr
  intro L
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop L)] with m hm
  dsimp [f]
  rw [move_lower (show L ≤ (m:ℝ)+1 by exact hm.trans (by simp))]

open Clock.Bulk.SK
lemma upper_cut {L b : ℝ} (g : Times n → ℂ) :
    (∫ t in clip L b n, g t ∂base (entire L) n) =
      ∫ t, ({u : Times n | ∀ i, u i ≤ b}.indicator g) t ∂base (entire L) n := by
  have u : MeasurableSet {t : Times n | ∀ i, t i ≤ b} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
  rw [← integral_indicator (clipMeas _ _ _)]
  apply integral_congr_ae
  filter_upwards [support (n := n) L] with t ht
  have h : t ∈ clip L b n ↔ ∀ i, t i ≤ b := by
    simp only [clip,Set.mem_pi,mem_univ,true_implies,mem_Icc]
    exact ⟨fun e i => (e i).2,fun e i => ⟨(ht i).1,e i⟩⟩
  by_cases k : ∀ i, t i ≤ b
  · exact (indicator_of_mem (h.mpr k) _).trans (indicator_of_mem k _).symm
  · exact (indicator_of_notMem (mt h.mp k) _).trans (indicator_of_notMem k _).symm

def EndsAt (F : Cutoffs → ℂ) : Prop :=
  (∀ a, 0 < a → Measurable (sampleAt F a)) ∧
  ∃ f : Wave, Measurable f ∧ ∀ L : ℝ, ∀ l : 0 < L,
    Tendsto (throughCut l F) future (𝓝 (f L))

lemma read_control {T : Layout n} {data : Spec n} {F : Signs n → Times n → ℂ}
    {i j : Fin n} {C : ℝ → ℝ}
    (h : ∀ L : ℝ, ∀ l : 0 < L, ControlledError l p s (C L) T data F i j) :
    EndsAt (fun w => dyson (window w) T (input p p.BG data) -
      segment w F i j (BD.Schlafli.approxMode s p.m)) := by
  refine ⟨?_,_,lower_meas _ (fun L l => (h L l).abs_int),fun L l => (h L l).common⟩
  intro a ha
  let g := delta p.m s F i j
  let E := {t : Times n | ∀ u, t u ≤ -a}
  have u : MeasurableSet E := by
    simp only [E,ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
  have e := (lower_meas (E.indicator g)
    (fun L l => (h L l).abs_int.indicator u)).indicator (measurableSet_Ioi (a := 0))
  convert e using 1
  funext L
  by_cases l : 0 < L
  · rw [indicator_of_mem (mem_Ioi.mpr l),← upper_cut]
    have b := neg_lt_zero.mpr ha
    have z := (h L l).at_cut (-a) b
    rw [difference,dite_eq_left b] at z
    rw [sampleAt,dite_eq_left (And.intro ha l)]
    exact z
  · simp [sampleAt,l]

theorem ends (R : Profile p) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (hd : 0 < d) (hD : 0 < D) (ps : 0 < s) (j : HardBand d D k)
    (mom : k 0+k 1+(k 2+k 3)=0) (eq : mag (k 0+k 1)=s) :
    EndsAt (residual p k s) := by
  have u (i : Item) (hi : i ∈ collapsed) : EndsAt (fun w =>
      i.d.start w p p.BG (i.reroute k) i.q - substitute w p s (i.reroute k) i.q i.d) := by
    obtain ⟨v,e⟩ := permute (routes i hi).1 j mom eq
    have r := (routes i hi).2
    cases z : i.d with
    | a x y =>
      exact read_control (C := fun L => normCost L (R.aCost d D L) 2)
        (fun _ l => (R.all_classes g pot hg l hd hD ps).a _ v e i.q x y)
    | b x y =>
      exact read_control (C := fun L => normCost L (R.bCost d D L) 3)
        (fun _ l => (R.all_classes g pot hg l hd hD ps).b _ v e i.q x y)
    | c x y both =>
      cases both
      · exact read_control (C := fun L => normCost L (R.cCost d D L) 4)
          (fun _ l => (R.all_classes g pot hg l hd hD ps).c _ v e i.q x y)
      · simp [z,allowed] at r
    | _ => simp [z,allowed] at r
  suffices ∀ S : List Item, S ⊆ collapsed →
      EndsAt (fun w => orders S w p p.BG k - leadingOrders S w p s k) from
    this collapsed (by rfl)
  intro S sub
  induction S with
  | nil =>
    refine ⟨?_,fun _ => 0,measurable_const,fun L l => tendsto_const_nhds.congr' ?_⟩
    · intro a _
      convert (measurable_const : Measurable (fun _ : ℝ => (0:ℂ))) using 1
      funext L
      simp [sampleAt,orders,leadingOrders]
    filter_upwards [self_mem_nhdsWithin] with b hb
    simp [throughCut,mem_Iio.mp hb,orders,leadingOrders]
  | cons i S ih =>
    obtain ⟨e,a,ha,x⟩ := u i (sub (List.mem_cons_self ..))
    obtain ⟨f,b,hb,y⟩ := ih (fun _ v => sub (List.mem_cons_of_mem _ v))
    refine ⟨?_,a+b,ha.add hb, fun L l => ((x L l).add (y L l)).congr' ?_⟩
    · intro t ht
      convert (e t ht).add (f t ht) using 1
      funext L
      by_cases l : 0 < L
      · simp only [Pi.add_apply,sampleAt,dite_eq_left (And.intro ht l),orders,leadingOrders,List.map_cons,List.sum_cons]
        ring
      · simp [sampleAt,l]
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [throughCut,dite_eq_left (mem_Iio.mp ht),orders,leadingOrders,List.map_cons,List.sum_cons]
    ring
end MWZ.Window.Late
