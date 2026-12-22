module
public import Clock.SoftRetardedWeighted
/-! The same retarded line grows at most linearly in the past. The
subtracted forcing is converted back to a Green bracket before taking
the early endpoint to infinity. -/
open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SoftRetarded
open InIn BD.Schlafli
variable {k m s : ℝ} {F G u v : Wave} (H : Vacuum k m) (l : ℝ) (c : ℂ)

def linearGrowth (u : Wave) := Reg u ∧ pastBound (fun t : ℝ => u t/t)

lemma linearGrowth.add (h : linearGrowth F) (g : linearGrowth G) : linearGrowth (F+G) := by
  refine ⟨h.1.add g.1,?_⟩
  simpa only [Pi.add_apply,add_div] using h.2.add g.2

lemma linearGrowth.sub (h : linearGrowth F) (g : linearGrowth G) : linearGrowth (F-G) := by
  refine ⟨h.1.sub g.1,?_⟩
  simpa only [Pi.sub_apply,sub_div] using h.2.sub g.2

lemma linearGrowth.mul (h : linearGrowth F) (r : Reg G) (g : pastBound G) :
    linearGrowth (fun t => F t*G t) := by
  refine ⟨h.1.mul r,?_⟩
  simpa only [one_mul,div_mul_eq_mul_div] using h.2.mul g

lemma linearGrowth.left (h : linearGrowth F) (A : ℂ) : linearGrowth (fun t => A*F t) :=
  ⟨h.1.const_mul _,by simpa only [mul_div_assoc] using h.2.const_mul_left A⟩

lemma linearGrowth.right (h : linearGrowth F) (A : ℂ) : linearGrowth (fun t => F t*A) :=
  h.mul continuousOn_const (tendsto_const_nhds.isBigO_one ℝ)

private lemma reciprocal : pastBound (fun t : ℝ => (t:ℂ)⁻¹) := by
  simpa using (tendsto_inv_atBot_zero (𝕜 := ℝ)).ofReal.isBigO_one ℝ

private lemma phase : Reg (power (ix l)) ∧ pastBound (power (ix l)) := by
  refine ⟨fun x hx => (power_deriv _ x hx).continuousAt.continuousWithinAt,?_⟩
  apply IsBigO.of_bound 1
  filter_upwards [eventually_lt_atBot 0] with x hx
  rw [power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr hx)]
  simp [ix]

private lemma bracket_bound (h : BDData k s u v) :
    pastBound (bracket (vacuumPart (k := k) (m := m) l) u v) := by
  have b := (h.incoming.2.isBigO_one ℝ).add (h.incoming.1.const_mul_left (freq k s))
  let w := weight (-l) m I (extNorm k)
  have e := h.incoming.1.mul reciprocal
  simp only [one_mul] at e
  have a := (e.const_mul_left (ix (-l))).sub b
  have d := (((phase (-l)).2.mul a).mul reciprocal).const_mul_left w
  simp only [mul_one] at d
  apply d.congr_left
  intro t
  simp only [bracket,vacuumPart,particular,localTerm,w]
  ring

private lemma inner_bound (hm : m ≠ 0) (h : Free k (Δ m) u v) (b : BDData k s u v)
    (hf : Reg F) (q : quad (F-forcing k (-l) m I (extNorm k)))
    (hF : pastBound (fun t : ℝ => F t/t)) :
    let g := fun t : ℝ => ∫ x in t..0, density u (F-forcing k (-l) m I (extNorm k)) x
    Reg g ∧ pastBound g := by
  let P := vacuumPart (k := k) (m := m) l
  have r := hf.sub P.cf
  have j := density_cont h r
  have hn : (-1:ℝ) < 0 := by norm_num
  constructor
  · intro t ht
    exact (intervalIntegral.integral_hasDerivAt_left (density_int h hm r q ht)
      (j.stronglyMeasurableAtFilter isOpen_Iio t ht)
      (j.continuousAt (Iio_mem_nhds ht))).continuousAt.continuousWithinAt
  · have x := (incoming_integral hn h b.incoming.1 hf hF).sub_const (bracket P u v (-1))
    have bnd := ((x.add_const (∫ t in (-1:ℝ)..0, density u (F-forcing k (-l) m I (extNorm k)) t)).isBigO_one ℝ).add
      (bracket_bound (m := m) l b)
    apply bnd.congr'
    · filter_upwards [eventually_lt_atBot 0] with t ht
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((j.mono (negInterval ht hn)).intervalIntegrable) (density_int h hm r q hn)]
      have e := coeff_finite P h hf ht hn
      unfold coeff at e
      change _ + _ + bracket P u v t = _
      linear_combination -e
    · exact EventuallyEq.rfl


private lemma growU : linearGrowth H.kernel.u :=
  ⟨fun x hx => (H.free.d x hx).continuousAt.continuousWithinAt,H.posData.incoming.1⟩

private lemma growV : linearGrowth H.kernel.v :=
  ⟨fun x hx => (H.negative.d x hx).continuousAt.continuousWithinAt,H.negData.incoming.1⟩

private lemma growW : linearGrowth (W H l) :=
  (linearGrowth.right (growU H) _).sub ((growV H).right _)

private lemma grow_tail (hm : m ≠ 0) (s : ℝ) (hs : (s:ℂ)^2=1) :
    linearGrowth (pastTail k l m H s hs) := by
  have r : Reg (bareSource l k s hs) := source_reg _ _ _ _
  have q : quad (bareSource l k s hs-forcing k (-l) m I (extNorm k)) :=
    residual_quad (U := external k s hs) (light_jet k s (extNorm k) hs) k (-l) m I 0
  obtain ⟨a,b⟩ := inner_bound l hm H.free H.posData r q (early l k s hs)
  obtain ⟨u,v⟩ := inner_bound l hm H.negative H.negData r q (early l k s hs)
  exact ((growV H).mul a b).sub ((growU H).mul u v)

private lemma grow_remnant (hm : m ≠ 0) (s : ℝ) (hs : (s:ℂ)^2=1) :
    linearGrowth (remnant k l m c s hs (pastTail k l m H s hs)) := by
  have e : linearGrowth (external k s hs).f :=
    ⟨(external k s hs).cf,(light_incoming k s (extNorm k) hs).1⟩
  have b : linearGrowth (fun _ => extNorm k) :=
    ⟨continuousOn_const,by simpa only [div_eq_mul_inv] using reciprocal.const_mul_left (extNorm k)⟩
  have r := ((e.sub b).mul (phase (-l)).1 (phase (-l)).2).left (I*(1-c)*χ 1 l m)
  simp only [mul_comm _ (power (ix (-l)) _)] at r
  exact ((grow_tail H l hm s hs).left c).add r


lemma grow_local : linearGrowth (localTerm (-l) m I (extNorm k)) := by
  have p := (phase (-l)).2.mul reciprocal
  simp only [one_mul,← div_eq_mul_inv] at p
  exact linearGrowth.right ⟨(phase (-l)).1,p⟩ _

lemma linearGrowth.congr (h : linearGrowth F) (e : EqOn F G (Iio 0)) :
    linearGrowth G := by
  refine ⟨h.1.congr e.symm,h.2.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_lt_atBot 0] with t ht using congrArg (·/(t:ℂ)) (e ht)

theorem grow_line (hm : m ≠ 0)
    (w : ∀ x : ℝ, x < 0 →
      let A := total k l m c (-1) (by norm_num)
      let B := total k l m c 1 (by norm_num)
      Tendsto (fun s => plus H.kernel (path s).a (path s).b A B x) atTop (𝓝 (F x)) ∧
      Tendsto (fun s => minus H.kernel (path s).a (path s).b A B x) atTop (𝓝 (G x))) :
    linearGrowth F ∧ linearGrowth G := by
  have a : Tendsto Cutoffs.a endFilter atBot := tendsto_iff_comap.mpr inf_le_left
  have b : Tendsto Cutoffs.b endFilter future := tendsto_iff_comap.mpr inf_le_right
  obtain ⟨_,_,_,_,rfl,rfl,r⟩ := full_mixing l c path (a.comp path_limit) (b.comp path_limit) H hm
  have aux (s : ℝ) (r : ℂ) (e : (s:ℂ) = r) (h : r^2=1) :
      linearGrowth (remnant k l m c r h (pastTail k l m H r h)) := by
    subst r
    exact grow_remnant H l c hm s h
  have p := aux (-1) (-1) (by simp) (by norm_num)
  have q := aux 1 1 (by simp) (by norm_num)
  have L := grow_local (k := k) (m := m) l
  have J := (growW H l).left c
  exact ⟨(J.add (L.add p)).congr (fun t ht => tendsto_nhds_unique (r t ht).1 (w t ht).1),
    (J.add (L.add q)).congr (fun t ht => tendsto_nhds_unique (r t ht).2 (w t ht).2)⟩

end Clock.Bulk.SoftRetarded
