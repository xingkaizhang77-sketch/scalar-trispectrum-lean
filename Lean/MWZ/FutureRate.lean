module
import all Clock.SoftRetarded
public import MWZ.EvenPaper
/-!
Quantitative verification for the ordered term. The scale parameter h and
reference endpoint b tend to zero with sqrt(h)/(-b) tending to zero.
All early hard mixing assignments keep their own branch propagators.
The final theorem starts with the unaltered physical samples.
-/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.FutureRate
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded
variable {v : ℝ} {F : Wave}
abbrev sector := Trace.two ⊓ 𝓟 {z : ℝ × ℝ | z.1 ≤ z.2}
lemma lower : Tendsto Prod.fst sector future := Trace.left.mono_left inf_le_left
lemma upper : Tendsto Prod.snd sector future := Trace.right.mono_left inf_le_left
lemma le : ∀ᶠ z in sector, z.1 ≤ z.2 := by
  exact inf_le_right (a := Trace.two) (show {z : ℝ × ℝ | z.1 ≤ z.2} ∈ 𝓟 _ from mem_principal_self _)
abbrev control (G : ℝ × ℝ → ℂ) := G =O[sector] fun z => Real.sqrt (-z.1)

lemma density_bound (hv : v ≠ 0) (hq : quad F) :
    control (fun z => ∫ t in z.1..z.2, density (Bulk.power (Δ v)) F t) := by
  obtain ⟨b,C,hb,hC,e⟩ := estimate (Trace.free v) hv hq
  apply IsBigO.of_bound (2*C)
  filter_upwards [lower.eventually (Ioo_mem_nhdsLT hb),upper.eventually self_mem_nhdsWithin,
    le] with z hx hd h
  have hn : z.2 < 0 := hd
  have B := (intervalIntegrable_iff_integrableOn_Icc_of_le hx.2.le).mp (maj_int C z.1)
  have a : IntervalIntegrable (maj C) volume z.1 z.2 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr (B.mono_set (Icc_subset_Icc_right hn.le))
  apply le_trans _ (show (∫ t in z.1..z.2, maj C t) ≤ (2*C) * ‖Real.sqrt (-z.1)‖ from ?_)
  · apply intervalIntegral.norm_integral_le_of_norm_le h _ a
    exact .of_forall fun t ht => e t ⟨hx.1.trans ht.1,ht.2.trans_lt hn⟩
  · have d := intervalIntegral.integral_add_adjacent_intervals a (maj_int C z.2)
    rw [maj_eval,maj_eval] at d
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),← d]
    exact le_add_of_nonneg_right (by positivity)

theorem packet_bound (hv : v ≠ 0) (U : Q 0) (l : ℝ) (P : Packet) (b : Bool) :
    control (fun z => ∫ t in z.1..z.2, Trace.form v U l P b z.2 t) := by
  induction P with
  | atom B F G =>
    have q : quad U.f := by simpa using U.jet
    have h := density_bound hv (q.times (bmul (oscGood l).2 (if b then F else G).bd))
    have hb : (fun x : ℝ × ℝ => B.f x.2) =O[sector] (fun _ => (1:ℝ)) := by
      apply IsBigO.of_bound (Classical.choose B.bd.exists_pos)
      filter_upwards [upper.eventually (Classical.choose_spec B.bd.exists_pos).2.bound] with x hx
      simpa using hx
    have r := hb.mul h
    simp only [one_mul] at r
    refine r.congr' ?_ (EventuallyEq.rfl)
    filter_upwards with z
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [Trace.form,density,Packet.atSK]
    ring
  | join P Q hp hq =>
    refine (hp.add hq).congr' ?_ (EventuallyEq.rfl)
    filter_upwards [lower.eventually self_mem_nhdsWithin,upper.eventually self_mem_nhdsWithin]
      with z x y
    rw [← intervalIntegral.integral_add (Trace.closed (v := v) U l P b z.2 x y) (Trace.closed (v := v) U l Q b z.2 x y)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [Trace.form,density,Packet.atSK]
    ring

variable (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j) (q y b : Bool) {a : ℝ}
lemma inner_bound (ha : a < 0) (hv : v ≠ 0) :
    control (Trace.inner p hj q y b ha v) := by
  refine (packet_bound hv (Trace.speed (mag j) b) (Split.freq p q) (Trace.packet p hj q y ha) b).congr' ?_ (EventuallyEq.rfl)
  filter_upwards [lower.eventually self_mem_nhdsWithin,upper.eventually self_mem_nhdsWithin]
    with z x d
  have e : z.1 < 0 ∧ z.2 < 0 := ⟨x,d⟩
  rw [Trace.inner,dite_eq_left e,subIntegral]
  apply intervalIntegral.integral_congr
  intro t ht
  have h := mem_Iio.mp (negInterval e.1 e.2 ht)
  have u := ofReal_ne_zero.mpr h.ne
  unfold lhs
  rw [Trace.hard_eq p hj q y b ha e.2 h]
  simp only [Trace.form,density,Trace.speed,vel]
  field_simp


lemma rem_bound (l : ℝ) (hv : v ≠ 0) (N : ℂ) (hq : quad (fun t => F t - N)) :
    control (Trace.rem l v N F) := density_bound hv ((oscGood l).2.times hq)
theorem contact_bound (hv : v ≠ 0) : control (Trace.contactRem p j q b v) := by
  let U := Trace.leg (mag j) b
  unfold Trace.contactRem
  apply rem_bound _ hv _
  rw [sq]
  exact (U.prod U).jet

theorem grad_bound (hv : v ≠ 0) : control (Trace.gradRem p i j q b v) := by
  unfold Trace.gradRem
  apply rem_bound _ hv _
  let U := Dyson.leg (mag j) b
  have h : quad (fun x => (x:ℂ)^2) := by
    apply IsBigO.of_bound 1
    filter_upwards with x
    simp
  have k : quad (vel U.v) := by simpa only [Trace.speed,U,sub_zero] using (Trace.speed (mag j) b).jet
  have f : bounded U.f := (Trace.leg (mag j) b).bd
  have g : bounded (vel U.v) := (Trace.speed (mag j) b).bd
  apply ((k.times g).add ((h.times (bmul f f)).const_mul_left (scalar i j))).neg_left.congr_left
  intro t
  simp only [Bulk.cross,InIn.contraction,vel,U]
  ring

lemma one_bound (ha : a<0) (hv : v ≠ 0) :
    control (Even.legDiff p q hj ha v) := by
  have u (y : Bool) := (inner_bound p hj q y true ha hv).sub (inner_bound p hj q y false ha hv)
  unfold Even.legDiff
  simp only [Fintype.sum_bool]
  exact (u true).add (u false)

lemma leading_bound (ha : a<0) (u : Bool) :
    let v := index p.m u
    (fun z : ℝ × ℝ => Order.basis p u z.1 *
      (I * (plainCoef p * (Trace.contactRem p j q true v z - Trace.contactRem p j q false v z) +
       gradCoef p q * (Trace.gradRem p i j q true v z - Trace.gradRem p i j q false v z)) +
       I * multiplier p * (Even.legDiff p q hj ha v z + Even.legDiff p q hi ha v z))) =O[sector]
       fun z => z.1^2 := by
  intro v
  have hv : v ≠ 0 := Trace.nz p (Flux.index_sq u p)
  have c := ((contact_bound p (j:=j) q true hv).sub
    (contact_bound p (j:=j) q false hv)).const_mul_left (plainCoef p)
  have d := ((grad_bound p (i:=i) (j:=j) q true hv).sub
    (grad_bound p (i:=i) (j:=j) q false hv)).const_mul_left (gradCoef p q)
  have t := ((one_bound p hj q ha hv).add (one_bound p hi q ha hv)).const_mul_left (I * multiplier p)
  have s := ((c.add d).const_mul_left I).add t
  obtain ⟨A,hA,r⟩ := s.exists_pos
  obtain ⟨B,hB,w⟩ := (free_control (Trace.free (-index p.m u)) (neg_ne_zero.mpr hv) (-1)).1
  apply IsBigO.of_bound (B*‖-deltaWeight p.m 1 u u‖*A)
  filter_upwards [lower.eventually (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)),r.bound] with z h hz
  have f := w z.1 h.1.le h.2
  rw [Order.basis,norm_mul,norm_mul]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right f (norm_nonneg _)) hz
    (norm_nonneg _) (by positivity)).trans
  have hn := neg_pos.mpr h.2
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg (sq_nonneg _),
    pow_succ (-z.1) 2,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn.le]
  apply le_of_eq
  linear_combination -B*‖-deltaWeight p.m 1 u u‖*z.1*A * Real.sq_sqrt hn.le

theorem quadratic (ha : a<0) :
    Even.stripKernel p q hi hj ha =O[sector] fun z => z.1^2 := by
  unfold Even.stripKernel
  simp only [Fintype.sum_bool]
  exact (leading_bound p hi hj q ha true).add (leading_bound p hi hj q ha false)

lemma square_far {d t : ℝ} (hd : d<0) (ht : t≤d) :
    ‖Trace.envelope t‖ ≤ (Real.sqrt (-d))⁻¹ * t^2 := by
  have n := neg_pos.mpr (ht.trans_lt hd)
  have m := neg_pos.mpr hd
  have l := Real.sqrt_le_sqrt (neg_le_neg ht)
  rw [Trace.envelope,Bulk.power,norm_cpow_eq_rpow_re_of_pos n,
    show (3/2:ℂ).re = (1:ℝ)+1/2 by norm_num,Real.rpow_add n,Real.rpow_one,
    ← Real.sqrt_eq_rpow,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left l (show 0 ≤ -t * Real.sqrt (-t) by positivity)).trans
  rw [mul_assoc,← sq,Real.sq_sqrt n.le,neg_mul_neg,← sq]

lemma whole (ha : a<0) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ d in future, ∀ t ∈ Icc a d,
      ‖Even.stripKernel p q hi hj ha (t,d)‖ ≤ C * t^2 := by
  obtain ⟨C,hC,B⟩ := (quadratic p hi hj q ha).exists_pos
  obtain ⟨s,hs,r,hr,m⟩ := mem_prod_iff.mp (eventually_inf_principal.mp B.bound)
  obtain ⟨y,hy,k⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
  obtain ⟨A,hA,H⟩ := ((Span.normalized_bound p hj q true hi ha).sub
    (Span.normalized_bound p hj q false hi ha)).exists_pos
  obtain ⟨S,u,T,v,w⟩ := mem_prod_iff.mp H.bound
  have f := Real.sqrt_pos.mpr (neg_pos.mpr hy)
  refine ⟨C + A * (Real.sqrt (-y))⁻¹,by positivity,?_⟩
  filter_upwards [hr,v,self_mem_nhdsWithin] with d hd g hd'
  intro t ht
  have l := ht.2.trans_lt (mem_Iio.mp hd')
  by_cases b : y<t
  · have h := m (show (t,d) ∈ s ×ˢ r from ⟨k ⟨b,l⟩,hd⟩) ht.2
    rw [Real.norm_of_nonneg (sq_nonneg _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  · have h := w (show (t,d) ∈ S ×ˢ T from ⟨(mem_principal.mp u) ⟨ht.1,l⟩,g⟩)
    simp only [mem_ofPred_eq] at h
    rw [← sub_div,Even.strip_eq p q hi hj ha (z:=(t,d)) ⟨l,hd'⟩,norm_one,mul_one,norm_div] at h
    have n : 0 < ‖Trace.envelope t‖ := by
      rw [Trace.envelope,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr l)]
      exact Real.rpow_pos_of_pos (neg_pos.mpr l) _
    apply ((div_le_iff₀ n).mp h).trans
    rw [add_mul,mul_assoc A]
    exact (mul_le_mul_of_nonneg_left (square_far hy (le_of_not_gt b)) hA.le).trans
      (le_add_of_nonneg_left (by positivity))

lemma uniform (ha : a<0) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x in Wedge.joint, ∀ t ∈ Icc (a/x.1) x.2,
      ‖Even.stripKernel p q hi hj ha (x.1*t,x.1*x.2) / (x.1:ℂ)^(3/2:ℂ)‖ ≤
         C * Real.sqrt x.1 * t^2 := by
  obtain ⟨C,hC,B⟩ := whole p hi hj q ha
  refine ⟨C,hC,?_⟩
  filter_upwards [Wedge.start,Wedge.both.eventually B] with x hx v
  intro t ht
  have h := hx.1
  have e := v (x.1*t) ⟨(div_le_iff₀' h).mp ht.1,mul_le_mul_of_nonneg_left ht.2 h.le⟩
  rw [norm_div,norm_cpow_eq_rpow_re_of_pos h]
  apply (div_le_div_of_nonneg_right e (Real.rpow_nonneg h.le _)).trans
  change C * (x.1*t)^2 / x.1 ^ (3/2:ℂ).re ≤ _
  have z : (3/2:ℂ).re = (1:ℝ) + 1/2 := by norm_num
  rw [z,Real.rpow_add h,Real.rpow_one,
    ← Real.sqrt_eq_rpow,div_le_iff₀ (by positivity)]
  apply le_of_eq
  linear_combination -C*x.1*t^2 * Real.sq_sqrt h.le



open MWZ.Order MWZ.Span MWZ.Spectrum
variable {e : ℝ} {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)

lemma invbound {u v : ℝ} (h : u≤v) (hv : v<0) (C : ℝ) (hc : 0≤C)
    (G : Wave) (m : ∀ t ∈ Icc u v, ‖G t‖ ≤ C*t^2) :
    ‖∫ t in u..v, (-1/(t:ℂ))^4 * G t‖ ≤ C / (-v) := by
  have f (t : ℝ) (ht : t ∈ uIcc u v) :
      HasDerivAt (fun y => C / (-y)) (C/t^2) t := by
    rw [uIcc_of_le h] at ht
    have g := ht.2.trans_lt hv
    convert ((hasDerivAt_const t C).div (hasDerivAt_id' t).neg (by linarith : -t ≠ 0)) using 1
    simp only [Pi.neg_apply]
    ring
  have d : ContinuousOn (fun t => C/t^2) (uIcc u v) := by
    rw [uIcc_of_le h]
    exact continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero _ (ht.2.trans_lt hv).ne)
  apply le_trans _ (show (∫ t in u..v, C/t^2) ≤ C/(-v) from ?_)
  · apply intervalIntegral.norm_integral_le_of_norm_le h _ d.intervalIntegrable
    apply Eventually.of_forall
    intro t ht
    have g := ht.2.trans_lt hv
    rw [norm_mul,norm_pow,norm_div,norm_neg,norm_one,norm_real,Real.norm_of_nonpos g.le]
    apply (mul_le_mul_of_nonneg_left (m t ⟨ht.1.le,ht.2⟩) (by positivity : 0 ≤ (1/(-t))^4)).trans
    have n := g.ne
    exact le_of_eq (by field_simp)
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt f d.intervalIntegrable]
    exact sub_le_self _ (div_nonneg hc (neg_pos.mpr (h.trans_lt hv)).le)

include hk hl in
lemma later_bound (he : 0<e) (he' : e≤1) (s : Signs 1) :
    ∃ A : ℝ, 0≤A ∧ ∀ t : ℝ, t<0 →
      ‖Tilt.tilt e (Even.mask (Even.bare p q k l) 0 true) s ![t]‖ ≤ A := by
  obtain ⟨C,d,c,v⟩ := direct_growth p hl hk (!q) none s
  obtain ⟨D,g,w⟩ := Tilt.degree_bound ((Tilt.Degree.const C).mul (Tilt.Degree.var.pow d))
  refine ⟨D/e^(0+1*d),by positivity,fun t ht => ?_⟩
  by_cases b : s 0 = true
  · simp only [Tilt.tilt,Even.mask,b,ite_true,Even.bare,norm_mul]
    have u := v ![t] t ht (fun i _ => by fin_cases i;exact le_rfl)
    exact (mul_le_mul_of_nonneg_left u (norm_nonneg _)).trans (w e he he' 1 ![t])
  · simp only [Tilt.tilt,Even.mask,ite_eq_right b,mul_zero,norm_zero]
    positivity

abbrev speedRate (x : ℝ × ℝ) := Real.sqrt x.1 / (-x.2)

include hk hl in
lemma integrated (ha : a<0) (he : 0<e) (he' : e≤1) (s : Signs 1) :
    (fun x : ℝ × ℝ => ∫ y, Tilt.tilt e (Even.mask (Even.bare p q k l) 0 true) s y *
      (Even.stripKernel p q hi hj ha (x.1*y 0,x.1*x.2) / (x.1:ℂ)^(3/2:ℂ))
        ∂Window.base (window (Even.R a x)) 1) =O[Wedge.joint] speedRate := by
  obtain ⟨C,hC,B⟩ := uniform p hi hj q ha
  obtain ⟨A,c,g⟩ := later_bound p q hk hl he he' s
  apply IsBigO.of_bound (A*C)
  filter_upwards [Wedge.start,B,Wedge.both.eventually (Ioo_mem_nhdsLT ha)] with x hx m u
  have hl' : a/x.1 ≤ x.2 := (div_le_iff₀' hx.1).mpr u.1.le
  let F := fun t => Tilt.tilt e (Even.mask (Even.bare p q k l) 0 true) s ![t] *
    (Even.stripKernel p q hi hj ha (x.1*t,x.1*x.2) / (x.1:ℂ)^(3/2:ℂ))
  have j (t : ℝ) (ht : t ∈ Icc (a/x.1) x.2) : ‖F t‖ ≤ (A*(C*Real.sqrt x.1))*t^2 := by
    unfold F
    rw [norm_mul]
    apply (mul_le_mul (g t (ht.2.trans_lt hx.2)) (m t ht) (norm_nonneg _) c).trans
    exact le_of_eq (by ring)
  have T := invbound hl' hx.2 _ (by positivity) F j
  have y (z : Times 1) : (![z 0] : Times 1) = z := by funext i;fin_cases i;rfl
  have w := Split.one (Even.R a x) F
  have d : (Even.R a x).a ≤ (Even.R a x).b := by
    rw [Even.R,Wedge.window_eq ha hx.2,back,dite_eq_left hx.1]
    exact hl'
  conv_rhs at w => rw [window,Dyson.Chart.integral _ d]
  have ea : (Even.R a x).a = a / x.1 ∧ (Even.R a x).b = x.2 := by
    rw [Even.R,Wedge.window_eq ha hx.2,back,dite_eq_left hx.1]
    exact ⟨rfl,rfl⟩
  change (∫ z, F (z 0) ∂Window.base (window (Even.R a x)) 1) =
    ∫ t in (Even.R a x).a..(Even.R a x).b, (-1/(t:ℂ))^4 * F t at w
  rw [ea.1,ea.2] at w
  have t := hx.2
  simp only [F,y] at w
  rw [w]
  apply T.trans
  rw [speedRate,Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (neg_pos.mpr t).le)]
  exact le_of_eq (by ring)

include hk hl in
theorem bound_row (ha : a<0) (he : 0<e) (he' : e≤1) :
    Even.stripRow p q hi hj ha k l e =O[Wedge.joint] speedRate := by
  unfold Even.stripRow against
  simp only [Window.Late.splitSigns,Window.Late.emptySigns,Fintype.sum_bool]
  exact (integrated p hi hj q hk hl ha he he' ![true]).add
    (integrated p hi hj q hk hl ha he he' ![false])

abbrev allowed := Wedge.joint ⊓ Filter.comap speedRate (𝓝 0)
lemma controlled : Tendsto speedRate allowed (𝓝 0) := tendsto_comap.mono_left inf_le_right
lemma begin_at : ∀ᶠ x in allowed, 0<x.1 ∧ x.2<0 := Wedge.start.filter_mono inf_le_left
lemma rescale {v : ℝ} (hv : 0<v) :
    Tendsto (fun x : ℝ × ℝ => (v*x.1,x.2)) allowed allowed := by
  refine tendsto_inf.mpr ⟨(Wedge.dilation hv).mono_left inf_le_left,tendsto_comap_iff.mpr ?_⟩
  have g := controlled.const_mul (Real.sqrt v)
  rw [mul_zero] at g
  apply g.congr
  intro t
  simp only [Function.comp_apply,speedRate,Real.sqrt_mul hv.le,mul_div_assoc]

open MWZ.Join
variable (r : ℝ) (G : ℝ → ℝ → ℂ)
lemma harmonics (g : Tendsto (fun t : ℝ × ℝ => G t.2 t.1) allowed (𝓝 0))
    (s : List Labels) :
    Tendsto (fun t : ℝ × ℝ => comb p r (G t.2) s t.1) allowed (𝓝 0) := by
  induction s with
  | nil => exact g
  | cons i s ih =>
    by_cases h : r = freqAt p i
    · simp only [comb,ite_eq_left h];exact ih
    let z := freqAt p i
    let c := stretch r z
    have l := ((ih.comp (rescale (Join.positive r z))).sub
      (ih.const_mul (tone z c))).div_const (tone r c - tone z c)
    rw [mul_zero,sub_zero,zero_div] at l
    simpa only [Function.comp_apply,comb,ite_eq_right h,c,z] using l

lemma eliminate (g : Tendsto (fun t : ℝ × ℝ => G t.2 t.1 / (t.1:ℂ)^(9/2:ℂ)) allowed (𝓝 0)) :
    Tendsto (fun t : ℝ × ℝ => Join.measured p r (G t.2) t.1) allowed (𝓝 0) := by
  have u : Tendsto (fun t : ℝ × ℝ => diff (G t.2) t.1) allowed (𝓝 0) := by
    have a := (g.comp (rescale (by norm_num : (0:ℝ)<4))).sub (g.const_mul (1/8:ℂ))
    rw [mul_zero,sub_zero] at a
    apply a.congr'
    filter_upwards [begin_at] with t ht
    rw [normalize _ 0 ht.1]
    simp only [Function.comp_apply,mul_zero,sub_zero]
  have v := ((harmonics p r (fun b => diff (G b)) u Finset.univ.toList).norm).div_const ‖modulated r‖
  rw [norm_zero,zero_div] at v
  apply squeeze_zero_norm' _ v
  filter_upwards [begin_at] with t ht
  simp only [Join.measured,norm_div,modulus r ht.1,div_one,le_refl]

variable {K : Mom} (h0 : 0<mag (K 0)) (h1 : 0<mag (K 1))
    (h2 : 0<mag (K 2)) (h3 : 0<mag (K 3))

include h0 h1 h2 h3 in
theorem zero (ha : a<0) (he : 0<e) (he' : e≤1) :
    Tendsto (Even.stripRead p K a e r) allowed (𝓝 0) := by
  have row (b : Bool) : Tendsto (fun x : ℝ × ℝ => Mean.cycle p b x.1 *
      Even.stripRow p b h0 h1 ha (K 2) (K 3) e x) allowed (𝓝 0) := by
    have t := (((bound_row p h0 h1 b h2 h3 ha he he').mono
      (show allowed ≤ Wedge.joint from inf_le_left)).trans_tendsto controlled).norm
    rw [norm_zero] at t
    apply squeeze_zero_norm' _ t
    filter_upwards [begin_at] with x hx
    rw [norm_mul,Mean.unit p b hx.1,one_mul]
  apply eliminate
  have v := tendsto_finsetSum Finset.univ (fun b _ => row b)
  simp only [Finset.sum_const_zero] at v
  apply v.congr'
  filter_upwards [begin_at] with x hx
  have d : (x.1:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hx.1.ne'))
  rw [Even.strip,dite_eq_left h0,dite_eq_left h1,dite_eq_left ha,mul_div_cancel_left₀ _ d]

open MWZ.Wedge MWZ.Probe
def Valid (H : Wedge.Path) := ∀ a e, a<0 → 0<e → e≤1 →
  Tendsto (fun x => (H a e x,-x)) pos0 allowed

theorem example_path : Valid (fun _ _ x => x^4) := by
  intro a e ha he he'
  have u : Tendsto (fun x : ℝ => x) pos0 (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have v : Tendsto (fun x : ℝ => x^4) pos0 pos0 := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using u.pow 4,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using pow_pos (mem_Ioi.mp hx) 4
  have b : Tendsto (fun x : ℝ => -x) pos0 future := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using u.neg,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using neg_lt_zero.mpr hx
  refine tendsto_inf.mpr ⟨v.prodMk b,tendsto_comap_iff.mpr ?_⟩
  apply u.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have m := (mem_Ioi.mp hx).ne'
  simp only [Function.comp_apply,speedRate,show x^4=(x^2)^2 by ring,neg_neg,Real.sqrt_sq (sq_nonneg _)]
  field_simp

section
variable {K : Mom} (shi : 0<mag (K 0)) (shj : 0<mag (K 1)) (shk : 0<mag (K 2))
    (shl : 0<mag (K 3)) (al : mag (K 0) = mag (K 1)) (hz : K 0+K 1=0) (hp : 0<p.l)
    {a : ℝ} (ha : a<0) (he : 0<e) (he' : e≤1)
    {H : Wedge.Path} (valid : Valid H)
    (F : ℝ → Cutoffs → ℝ → ℂ)
    (hf : ∀ᶠ h in pos0, ∀ w, F e w h = Join.integral w p K e h)

include shi shj shk shl al hz hp ha he he' valid hf
set_option maxHeartbeats 700000 in
theorem limit (s : ℝ) :
    Tendsto (Wedge.test p F H e a s) pos0
      (𝓝 (Wedge.group p (Wedge.coeff p K e (frozen p K a)) s)) := by
  have z := (Even.strip_test p shk shl al hz hp ha he he' shi shj s (F e) hf
    allowed inf_le_left 0).mpr (zero p s shi shj shk shl ha he he')
  rw [add_zero] at z
  apply (z.comp (valid a e ha he he')).congr
  intro x
  simp only [Function.comp_apply,Wedge.readAt,Wedge.test]

theorem restore (x : ℝ) :
    Wedge.recover p F H e a x = synthesis p (Wedge.coeff p K e (frozen p K a)) x := by
  unfold Wedge.recover
  have f (s : ℝ) (hs : s ∈ Finset.univ.image (freqAt p)) :
      tone s x * limUnder pos0 (Wedge.test p F H e a s) =
      tone s x * Wedge.group p (Wedge.coeff p K e (frozen p K a)) s := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    rw [(limit p shi shj shk shl al hz hp ha he he' valid F hf (freqAt p i)).limUnder_eq]
  rw [Finset.sum_congr rfl f]
  simp only [Wedge.group,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  have j (i : Join.Labels) : freqAt p i ∈ Finset.univ.image (freqAt p) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp only [Finset.sum_ite_eq,j,ite_true,Fintype.sum_prod_type]
  rfl

end

section
variable (K : Mom) (shi : 0<mag (K 0)) (shj : 0<mag (K 1)) (shk : 0<mag (K 2))
    (shl : 0<mag (K 3)) (al : mag (K 0) = mag (K 1)) (hz : K 0+K 1=0) (hp : 0<p.l)
    (eq : mag (K 2) = mag (K 3)) (z : K 2+K 3=0)
    {H : Wedge.Path} (valid : Valid H)
    (F : ℝ → Cutoffs → ℝ → ℂ)
    (hf : ∀ d, 0<d → ∀ᶠ h in pos0, ∀ w, F d w h = Join.integral w p K d h)
include shi hp shk shl shj al hz eq z valid hf
theorem average (hα : p.α ≠ 0) (hh : 0<h) (hr : mag (K 1) ≤ mag (K 3)/h) :
    Evaluates (moving p F H h)
      (Local.printedLocal p (mag (K 1)) (mag (K 3)/h) -
        (h:ℂ)^(9/2:ℂ) * released p K h) := by
  obtain ⟨L,M,N⟩ := Wedge.common p K shj shk shl al hz eq z hp hα hh hr
  refine ⟨L,fun e he => ?_,N⟩
  have he' := lt_min he one_pos
  have h1 := min_le_right e (1:ℝ)
  have same (w : Cutoffs) : Wedge.recover p F H (min e 1) w.a h =
      Join.rebuild p (before (factored p K (min e 1)) w.a) h :=
    (FutureRate.restore p shi shj shk shl al hz hp w.ha he' h1 valid F (hf _ he') h).trans
      (Wedge.identify w p K shj shk shl al hz hp h he' h1).symm
  simpa only [Wedge.observe,Wedge.moving,Join.avg,same] using M e he

end

open Clock.Paper
set_option maxHeartbeats 1600000 in
theorem paper {u v : ℝ} (hu : 0<u) (hv : 0<v) (uv : u≤v) (hp : 0<p.l) (hα : p.α≠0)
    (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    {H : Wedge.Path} (valid : Valid H) (x : ℝ) (hx : 0<x) (le : u≤v/x) :
    let K := Geometry.quad u v 0
    Evaluates (result p u v H x) (Local.printedLocal p u (v/x) -
      (x:ℂ)^(9/2:ℂ) * released p K x) ∧
    (∀ s, 0<s → signal p u v H x s =
      (TeX.collapsedFinite p.α p.Λ p.c p.l p.m u u (v/x) (v/x) s : ℂ) -
        Trace.harmonics p (Span.change K x)) := by
  intro K
  obtain ⟨Y,G⟩ := Geometry.realizable hu hv
  have m := Common.sorted_quad hu hv uv
  have f (i : Fin 4) : 0<mag (K i) := by
    have uu := Trace.pos G i i.isLt
    rw [m] at uu
    exact uu
  obtain ⟨_,a,_,b⟩ := Geometry.lengths hu hv (left_mem_Icc.mpr (lt_min hu hv).le)
  have t : mag (K 1) = u := a
  have y : mag (K 3) = v := b
  have i := Trace.aligned G
  have j := Surface.early G
  rw [m] at i j
  have l : mag (K 1) ≤ mag (K 3)/x := by rw [t,y]; exact le
  have g₃ := FutureRate.average p K (f 0) (f 1) (f 2) (f 3) i.1.1 j hp i.1.2 i.2 valid _
    (Wedge.samples p hu hv) hα hx l
  rw [t,y] at g₃
  refine ⟨g₃,fun s hs => ?_⟩
  have h₀ := Replay.evaluate p (Sample.wave p g pot hg hp hα hu hv uv hx le)
  rw [← Replay.combined p g pot hg hp hα hu hv uv hx le hs,Wedge.signal,Replay.signal,h₀,
    read_value p H g₃]


end MWZ.FutureRate
end
