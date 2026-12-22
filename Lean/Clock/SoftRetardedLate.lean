module
public import Clock.SoftRetardedFull
public import Clock.BDModeReal
/-! Two-frequency expansion of the soft line on the real-time contour.
The two amplitudes use the same subtracted Wightman integrals. -/
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Bulk.SoftRetarded
open InIn BD

variable {k m : ℝ} (H : Vacuum k m) (l : ℝ) (c : ℂ)

def incomingMoment (H : Vacuum k m) (l : ℝ) :=
  -I*(past (-1) H.u (Fminus (k := k) l) + coeff (vacuumPart (k := k) (m := m) l) (-1) 0 H.u H.du (Fminus (k := k) l))

def outgoingMoment (H : Vacuum k m) (l : ℝ) :=
  -(past (-1) H.v (Fplus (k := k) l) + coeff (vacuumPart (k := k) (m := m) l) (-1) 0 H.v H.dv (Fplus (k := k) l))

def greenMix (y : ℝ) :=
  conj (late (-y))*incomingMoment H l - late y*outgoingMoment H l

def oscillations (k m : ℝ) (f : ℝ → ℂ) (t : ℝ) :=
  f m*(↑(-k*t:ℝ):ℂ)^ix m + f (-m)*(↑(-k*t:ℝ):ℂ)^ix (-m)

private lemma real_pow {z : ℂ} {x : ℝ} (hx : 0 < x) :
    conj ((x:ℂ)^z) = (x:ℂ)^(conj z) := by
  rw [cpow_conj _ _ (by simp [arg_ofReal_of_nonneg hx.le,Real.pi_ne_zero.symm]),conj_ofReal]

private lemma W_form (t : ℝ) :
    W H l t = conj (H.u t)*incomingMoment H l - H.u t*outgoingMoment H l := by
  simp only [W,wightman,Vacuum.kernel,incomingMoment,outgoingMoment,Vacuum.v]
  ring

lemma late_W (h : EqOn H.u (Schlafli.mode k m) (Iio 0)) :
    Tendsto (fun t : ℝ => W H l t / power (3/2) t -
      oscillations k m (greenMix H l) t) future (𝓝 0) := by
  have e := Schlafli.late_mode H.pos m
  have b := ((continuous_star.continuousAt.tendsto.comp e).mul_const (incomingMoment H l)).sub
    (e.mul_const (outgoingMoment H l))
  simp only [star_zero,zero_mul,sub_zero] at b
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have p := mul_pos_of_neg_of_neg (neg_lt_zero.mpr H.pos) (mem_Iio.mp ht)
  have a (y : ℝ) : conj (ix y) = ix (-y) := by simp [ix]
  rw [W_form,h ht]
  simp only [Function.comp_apply,star_def,map_div₀,map_sub,map_add,map_mul,power,
    real_pow (neg_pos.mpr (mem_Iio.mp ht)),real_pow p,map_ofNat,a,neg_neg,oscillations,greenMix]
  ring

lemma vanishing {R : Wave} (hr : quad R) :
    Tendsto (fun t => R t / power (3/2) t) future (𝓝 0) := by
  have z := hr.mul (isBigO_refl (fun t => (power (3/2) t)⁻¹) future).norm_right
  simp only [← div_eq_mul_inv] at z
  apply z.trans_tendsto
  have e := (power_small 0).norm
  rw [norm_zero] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn := neg_pos.mpr (mem_Iio.mp ht)
  rw [norm_div,power,norm_cpow_eq_rpow_re_of_pos hn,norm_real,Real.norm_eq_abs,abs_of_neg (mem_Iio.mp ht),
    norm_inv,power,norm_cpow_eq_rpow_re_of_pos hn,← div_eq_mul_inv]
  norm_num [Δ,ix]
  rw [div_eq_div_iff hn.ne' (Real.rpow_pos_of_pos hn _).ne',← Real.rpow_add hn]
  norm_num
  ring


def reads (k l m : ℝ) (c : ℂ) (A : ℝ → ℂ) (Q : Wave) : Prop :=
  Tendsto (fun t => (Q t - localTerm (-l) m I (extNorm k) t) / power (3/2) t -
    c*oscillations k m A t) future (𝓝 0)

private lemma read_line (h : EqOn H.u (Schlafli.mode k m) (Iio 0))
    {R : Wave} (hr : quad R) :
    reads k l m c (greenMix H l)
      (fun t => c*W H l t + (localTerm (-l) m I (extNorm k) t + R t)) := by
  have e := ((late_W H l h).const_mul c).add (vanishing hr)
  rw [mul_zero,zero_add] at e
  apply e.congr'
  exact .of_forall fun t => by ring

/-- (B.2) and (B.4) on both branches, with the oscillation amplitudes
expressed as convergent Green integrals. The contour endpoints are
removed first, then the open vertex is taken to late times. -/
theorem late_sk (hm : m ≠ 0) (h : EqOn H.u (Schlafli.mode k m) (Iio 0))
    {ι : Type} {f : Filter ι} (C : ι → Cutoffs)
    (ha : Tendsto (fun i => (C i).a) f atBot)
    (hb : Tendsto (fun i => (C i).b) f future) :
    let F := total k l m c (-1) (by norm_num)
    let G := total k l m c 1 (by norm_num)
    ∃ P Q : Wave, reads k l m c (greenMix H l) P ∧ reads k l m c (greenMix H l) Q ∧
      ∀ x : ℝ, x < 0 →
        Tendsto (fun i => plus H.kernel (C i).a (C i).b F G x) f (𝓝 (P x)) ∧
        Tendsto (fun i => minus H.kernel (C i).a (C i).b F G x) f (𝓝 (Q x)) := by
  obtain ⟨R,S,r,s,_,_,v⟩ := full_mixing l c C ha hb H hm
  exact ⟨_,_,read_line H l c h r,read_line H l c h s,v⟩

/-- The comparison between the Green and Mellin prescriptions reduces
to two one-dimensional moment identities, independent of the choice
of heavy power and of the derivative coupling. -/
theorem greenMix_eq (hl : 0 < l)
    (a : incomingMoment H l = (k:ℂ)^(BD.a (-l))*ray l m 1)
    (b : outgoingMoment H l = (k:ℂ)^(BD.a (-l))*ray l m (-1)) (y : ℝ) :
    greenMix H l y = (k:ℂ)^(BD.a (-l))*g l m y := by
  rw [greenMix,a,b,← mix_eq l m y hl,mix]
  ring

end Clock.Bulk.SoftRetarded
