module
public import Clock.SoftRetardedMatch

/-! Exact dilation of both ordered mixed propagators. The physical soft
momentum k is positive and the conformal times are negative. -/
open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Bulk.SoftRetarded
open InIn BD.Schlafli

variable {k m : ℝ} (H : Vacuum k m) (U : Vacuum 1 m) (l : ℝ) (c : ℂ)

def dilation (k l : ℝ) := (k:ℂ)^(-3+ix l)
def rescale (k l : ℝ) (P : Wave) : Wave := fun t => dilation k l * P (k*t)

def scale (k : ℝ) := (k:ℂ)^(3/2:ℂ)

private lemma scale_ne (hk : 0 < k) : scale k ≠ 0 :=
  cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hk.ne'))

private lemma scale_sq (hk : 0 < k) : scale k * scale k = (k:ℂ)^3 := by
  rw [scale,← cpow_add _ _ (ofReal_ne_zero.mpr hk.ne'),
    show (3/2:ℂ)+3/2=↑(3:ℕ) by norm_num,cpow_natCast]

private lemma scale_real (hk : 0 < k) : conj (scale k) = scale k := by
  have h : ((k:ℂ)).arg ≠ Real.pi := by rw [arg_ofReal_of_nonneg hk.le];exact Real.pi_ne_zero.symm
  unfold scale
  conv => rhs; rw [← show conj (3/2:ℂ) = 3/2 by simp [map_ofNat]]
  rw [cpow_conj _ _ h,conj_ofReal]

lemma power_scaled {t : ℝ} (hk : 0 < k) (ht : t < 0) (z : ℂ) :
    power z (k*t) = (k:ℂ)^z * power z t := by
  simp only [power,← mul_neg,ofReal_mul,
    mul_cpow_ofReal_nonneg hk.le (neg_pos.mpr ht).le]

lemma heavy (hm : m ≠ 0) {t : ℝ} (ht : t < 0) :
    U.kernel.u (k*t) = scale k * H.kernel.u t ∧ U.kernel.v (k*t) = scale k * H.kernel.v t := by
  have e : U.u (k*t) = scale k * H.u t := by
    rw [(mode_eq U.pos hm U.free U.field).1 (mul_neg_of_pos_of_neg H.pos ht),
      (mode_eq H.pos hm H.free H.field).1 ht,BD.Schlafli.mode,BD.Schlafli.mode,
      power_scaled H.pos ht,neg_one_mul,neg_mul,scale,mul_assoc]
  simp only [Vacuum.kernel,Vacuum.v,e,map_mul,scale_real H.pos]
  exact ⟨trivial,by ring⟩

private lemma dilate_source (hk : 0 < k) (s : ℂ) (hs : s^2 = 1) {t : ℝ} (ht : t < 0) :
    total k l m c s hs t = dilation k l * total 1 l m c s hs (k*t) := by
  have kn := ofReal_ne_zero.mpr hk.ne'
  have e : dilation k l * (k:ℂ)^ix (-l) = 1/(k:ℂ)^3 := by
    rw [dilation,← cpow_add _ _ kn,
      show -3+ix l+ix (-l) = -↑(3:ℕ) by unfold ix;push_cast;ring,
      cpow_neg,cpow_natCast,one_div]
  simp only [total,source,power_scaled hk ht,external,light,vel,plane,extNorm,ofReal_one,
    ofReal_mul,one_pow,one_mul,mul_one]
  rw [show -I*k*s*t = -I*s*((k:ℂ)*t) by ring]
  rw [← mul_assoc (dilation k l),← mul_assoc (dilation k l),e]
  field_simp

private lemma dilate_int {V v : Wave} (hk : 0 < k)
    (h : ∀ t : ℝ, t < 0 → V (k*t) = scale k*v t)
    (s : ℂ) (hs : s^2 = 1) {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    (∫ t in a..b, density v (total k l m c s hs) t) =
      dilation k l * scale k * (∫ t in k*a..k*b, density V (total 1 l m c s hs) t) := by
  rw [← intervalIntegral.smul_integral_comp_mul_left,real_smul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have hn := mem_Iio.mp (negInterval ha hb ht)
  have kn := ofReal_ne_zero.mpr hk.ne'
  have tn := ofReal_ne_zero.mpr hn.ne
  simp only [density,h t hn,dilate_source l c hk s hs hn,ofReal_mul]
  field_simp
  ring_nf
  rw [sq,scale_sq hk]

theorem dilate_sk (hm : m ≠ 0) {a b x : ℝ} (ha : a < 0) (hb : b < 0) (hx : x < 0) :
    let F := fun p => total p l m c (-1) (by norm_num)
    let G := fun p => total p l m c 1 (by norm_num)
    plus H.kernel a b (F k) (G k) x =
      dilation k l*plus U.kernel (k*a) (k*b) (F 1) (G 1) (k*x) ∧
    minus H.kernel a b (F k) (G k) x =
      dilation k l*minus U.kernel (k*a) (k*b) (F 1) (G 1) (k*x) := by
  have p := dilate_int (m := m) l c H.pos (fun t ht => (heavy H U hm ht).1)
  have q := dilate_int (m := m) l c H.pos (fun t ht => (heavy H U hm ht).2)
  simp only [plus,minus,(heavy H U hm hx).1,(heavy H U hm hx).2,
    p _ _ hx hb,p _ _ ha hb,p _ _ ha hx,q _ _ hx hb,q _ _ ha hb,q _ _ ha hx]
  constructor <;> ring

def endFilter := comap Cutoffs.a atBot ⊓ comap Cutoffs.b future
private def dilateWindow (hk : 0 < k) (B : Cutoffs) : Cutoffs :=
  ⟨k*B.a,k*B.b,mul_neg_of_pos_of_neg hk B.ha,mul_neg_of_pos_of_neg hk B.hb⟩

private lemma window_limit (hk : 0 < k) {ι : Type} {f : Filter ι} (C : ι → Cutoffs)
    (ha : Tendsto (fun i => (C i).a) f atBot) (hb : Tendsto (fun i => (C i).b) f future) :
    Tendsto (fun i => dilateWindow hk (C i)) f endFilter := by
  apply tendsto_inf.mpr
  constructor
  · apply tendsto_comap_iff.mpr
    exact ha.const_mul_atBot hk
  · apply tendsto_comap_iff.mpr
    apply tendsto_nhdsWithin_iff.mpr
    have p := (hb.mono_right nhdsWithin_le_nhds).const_mul k
    rw [mul_zero] at p
    exact ⟨p,.of_forall fun i => (dilateWindow hk (C i)).hb⟩

/-- Pointwise limits of regular finite-window lines are measurable on
each negative-time window, also after a dilation. -/
def temporal (P : Wave) : Prop :=
  ∃ L : ℝ → Wave, (∀ s, Reg (L s)) ∧
    ∀ x : ℝ, x < 0 → Tendsto (fun s => L s x) atTop (𝓝 (P x))

def path (s : ℝ) : Cutoffs :=
  ⟨-Real.exp s,-Real.exp (-s),neg_lt_zero.mpr (Real.exp_pos _),neg_lt_zero.mpr (Real.exp_pos _)⟩

lemma path_limit : Tendsto path atTop endFilter := by
  apply tendsto_inf.mpr
  constructor
  · exact tendsto_comap_iff.mpr (tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop)
  apply tendsto_comap_iff.mpr
  apply tendsto_nhdsWithin_iff.mpr
  have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot (G := ℝ))).neg
  rw [neg_zero] at h
  exact ⟨h,.of_forall fun s => (path s).hb⟩

private lemma temporal_limit (V : Vacuum 1 m) {F G P Q : Wave} (hf : Reg F) (hg : Reg G)
    (w : ∀ x : ℝ, x < 0 →
      Tendsto (fun B => plus V.kernel B.a B.b F G x) endFilter (𝓝 (P x)) ∧
      Tendsto (fun B => minus V.kernel B.a B.b F G x) endFilter (𝓝 (Q x))) :
    temporal P ∧ temporal Q := by
  have h (s : ℝ) := from_ordered V.kernel ((path s).window 0 m) hf hg
  constructor
  · refine ⟨fun s => plus V.kernel (path s).a (path s).b F G,?_,
      fun x hx => (w x hx).1.comp path_limit⟩
    intro s
    have e := (((path s).window 0 m).solve (forward ((path s).window 0 m)
      V.kernel G) F hf).cont
    rw [(h s).1] at e
    exact e
  · refine ⟨fun s => minus V.kernel (path s).a (path s).b F G,?_,
      fun x hx => (w x hx).2.comp path_limit⟩
    intro s
    have e := (((path s).window 0 m).solve (backward ((path s).window 0 m)
      V.kernel F) G hg).cont
    rw [(h s).2] at e
    exact e

/-- A single pair of dimensionless functions works for every soft
momentum and for every path removing the mixing-vertex cutoffs. -/
theorem physical_soft_limit (l m : ℝ) (c : ℂ) (hl : 0 < l) (hm : m ≠ 0) :
    ∃ P Q : Wave, temporal P ∧ temporal Q ∧
      reads 1 l m c (BD.g l m) P ∧ reads 1 l m c (BD.g l m) Q ∧
      ∀ {k : ℝ} (H : Vacuum k m) {ι : Type} {f : Filter ι} (C : ι → Cutoffs),
        Tendsto (fun i => (C i).a) f atBot → Tendsto (fun i => (C i).b) f future →
        ∀ x : ℝ, x < 0 →
        let F := total k l m c (-1) (by norm_num)
        let G := total k l m c 1 (by norm_num)
        Tendsto (fun i => plus H.kernel (C i).a (C i).b F G x) f (𝓝 (rescale k l P x)) ∧
        Tendsto (fun i => minus H.kernel (C i).a (C i).b F G x) f (𝓝 (rescale k l Q x)) := by
  let V := vacuum one_pos hm
  have a : Tendsto Cutoffs.a endFilter atBot := tendsto_iff_comap.mpr inf_le_left
  have b : Tendsto Cutoffs.b endFilter future := tendsto_iff_comap.mpr inf_le_right
  obtain ⟨P,Q,p,q,w⟩ := soft_mixing V l hm hl c id a b
  simp only [ofReal_one,one_cpow,one_mul] at p q
  have r := temporal_limit V (F := total 1 l m c (-1) (by norm_num))
    (G := total 1 l m c 1 (by norm_num)) (source_reg _ _ _ _) (source_reg _ _ _ _) w
  refine ⟨P,Q,r.1,r.2,p,q,?_⟩
  intro k H ι f C ha hb x hx
  obtain ⟨u,v⟩ := w (k*x) (mul_neg_of_pos_of_neg H.pos hx)
  have e := window_limit H.pos C ha hb
  constructor
  · apply ((u.comp e).const_mul (dilation k l)).congr'
    exact .of_forall fun i => (dilate_sk H V l c hm (C i).ha (C i).hb hx).1.symm
  · apply ((v.comp e).const_mul (dilation k l)).congr'
    exact .of_forall fun i => (dilate_sk H V l c hm (C i).ha (C i).hb hx).2.symm

end Clock.Bulk.SoftRetarded
