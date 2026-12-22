module
public import MWZ.FluxMoment
public import Clock.Moduli
/-! Evaluate the finite Wronskian absolutely, including the hard
momentum phase and both orientations of the heavy field. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Flux
open InIn SoftRetarded MWZ.Window MWZ.Window.Split
variable {k m : ℝ} (H : Vacuum k m) (l v : ℝ)
include H in
lemma dual_coef :
    conj (coef k (-v)) =
    -2 * ix v * conj (BD.late v) * (k:ℂ)^ix (-v) := by
  simp only [coef,map_mul,map_neg,map_ofNat,neg_neg]
  have z : conj ((k:ℂ)^ix v) = (k:ℂ)^ix (-v) := by
    rw [show ix (-v) = conj (ix v) by simp [ix],cpow_conj _ _ (by
      rw [arg_ofReal_of_nonneg H.pos.le]; exact Real.pi_ne_zero.symm),conj_ofReal]
  rw [z,show conj (ix (-v)) = ix v by simp [ix]]

lemma answer :
    coef k v * whole k l m (legSign true) (leg_eq true) H.v H.dv -
      I * conj (coef k (-v)) * whole k l m (legSign false) (leg_eq false) H.u H.du =
    -2 * ix v * (k:ℂ)^ix (-v) * greenMix H l (-v) := by
  rw [dual_coef H v]
  simp only [greenMix,neg_neg,incomingMoment,outgoingMoment,Fminus,Fplus,coef,whole,bare,legSign,
    Dyson.branchSign]
  ring!

lemma mirror :
    greenMix H (-l) (-v) = -conj (greenMix H l v) := by
  simp only [greenMix,moments_conj,map_sub,map_mul,neg_neg,starRingEnd_self_apply]
  ring

variable (p : Model) {j : Vec} (hj : 0 < mag j) (q : Bool)
def signed (p : Model) (q : Bool) (v : ℝ) := if q then conj (BD.g p.l p.m v) else BD.g p.l p.m (-v)
def final (p : Model) (k : ℝ) (q : Bool) (v : ℝ) :=
  extNorm k * (p.α/p.Λ:ℂ) * p.c * (-2 * ix v) *
    (k:ℂ)^(-(3/2:ℂ) + ix (chem p q-v)) * signed p q v

lemma to_final (hl : 0 < p.l) (H : Vacuum k p.m) :
    extNorm k * scale p q * p.c * (-2 * ix v * (k:ℂ)^ix (-v) * greenMix H (chem p q) (-v)) =
      final p k q v := by
  have hm := (Action.mu_pos p.principal).ne'
  have n := ofReal_ne_zero.mpr H.pos.ne'
  have J (w : ℝ) : -(3/2:ℂ)+ix (w-v) = ix (-v) + (-(3/2:ℂ)+ix w) := by
    unfold ix;push_cast;ring
  rw [final,J,cpow_add _ _ n]
  cases q
  · simp only [signed,chem,scale,Split.freq,Bool.false_eq_true,ite_false,neg_neg,greenMix_eval H p.l hm hl]
    ring
  · have z : conj ((k:ℂ)^(-(3/2:ℂ) + ix p.l)) = (k:ℂ)^(-(3/2:ℂ)+ix (-p.l)) := by
      rw [show -(3/2:ℂ)+ix (-p.l) = conj (-(3/2:ℂ)+ix p.l) by simp [ix,map_ofNat],
        cpow_conj _ _ (by rw [arg_ofReal_of_nonneg H.pos.le]; exact Real.pi_ne_zero.symm),conj_ofReal]
    simp only [signed,chem,scale,Split.freq,ite_true,mirror H,greenMix_eval H p.l hm hl,map_mul,z]
    ring

theorem eval (hl : 0 < p.l) :
    Tendsto (fun a => value p hj q true a v + value p hj q false a v) atBot
      (𝓝 (final p (mag j) q v)) := by
  let V := vacuumAt p hj
  have a := coeff_total p q true V.negative V.negData.incoming (by simp [legSign,Dyson.branchSign])
  have b := coeff_total p q false V.free V.posData.incoming (by simp [legSign,Dyson.branchSign])
  have z := ((a.const_mul (coef (mag j) v)).sub (b.const_mul (I * conj (coef (mag j) (-v))))).const_mul
    (extNorm (mag j))
  rw [← to_final v p q hl V,← answer V (chem p q) v]
  convert z using 2
  · simp only [value,finite,coeffAt,V]
    ring
  · ring

lemma g_ne {l m w : ℝ} (hl : 0 < l) (hm : 0 < m) (hw : w^2=m^2) :
    BD.g l m w ≠ 0 := by
  have a := BD.sh_pos hl
  have b := BD.sh_pos hm
  have u := BD.ch_pos (l+w)
  have x := BD.D_pos (l+m)
  have y := BD.D_pos (l-m)
  have z : 0 < Complex.normSq (BD.g l m w) := by
    rw [BD.mod_g _ _ _ hl hm (sq_eq_sq_iff_eq_or_eq_neg.mp hw)]
    positivity
  exact fun e => z.ne' (by rw [e];simp)

theorem final_ne (hk : 0 < k) (hl : 0 < p.l) (ha : p.α ≠ 0) (hc : p.c ≠ 0)
    (hv : v^2=p.m^2) : final p k q v ≠ 0 := by
  have hm : 0 < p.m := Action.mu_pos p.principal
  have z : v ≠ 0 := fun e => (pow_ne_zero 2 hm.ne') (by rw [← hv,e];norm_num)
  have g : signed p q v ≠ 0 := by
    cases q
    · exact g_ne hl hm (by rw [neg_sq,hv])
    · simpa only [signed,ite_true,map_ne_zero] using g_ne hl hm hv
  have u := ofReal_ne_zero.mpr hk.ne'
  unfold final extNorm ix
  have a := ofReal_ne_zero.mpr ha
  have b := ofReal_ne_zero.mpr p.scale_pos.ne'
  have c := ofReal_ne_zero.mpr hc
  have d := ofReal_ne_zero.mpr z
  exact mul_ne_zero (mul_ne_zero (by simp [u,a,b,c,d]) (cpow_ne_zero_iff.mpr (.inl u))) g
end MWZ.Flux
