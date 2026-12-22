module
public import MWZ.ExchangeCarrierLate
public import MWZ.ExchangeSqueezedPathAsymptote

/-! A physical hard leg for either contour sign. The frequency of the
outgoing hard response adds to the external hard energy. Normalization
and both hard lengths may move on the path. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCarrier
open MWZ.Window (Model)
open MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeLate
open Clock.Bulk.SoftRetarded (power_scaled)

def speed (a : Bool) := -I * Dyson.branchSign a
def leg (P : Bool → Wave) (a : Bool) (r y : ℝ) (N : ℂ) (e t : ℝ) :=
  InIn.damping e (-t) * (N * exp (-I*Dyson.branchSign a*r*t) * conj (P (!a) (y*t))) / (t:ℂ)^2

def rem (P : Bool → Wave) (a : Bool) (l : ℝ) (A B C D : ℂ) (t : ℝ) :=
  conj (P (!a) t) - exp (speed a*t) * (A*(t:ℂ) + B + Bulk.power (ix l) t * (C*(t:ℂ)+D))

variable {p : Model} {P : Bool → Wave} {a : Bool} {r y : ℝ → ℝ} {N : Wave} {A B C D : ℂ}

lemma speed_im (a : Bool) (t : ℝ) : ‖exp (speed a*t)‖ = 1 := by
  cases a <;> simp [norm_exp,speed,Dyson.branchSign]

lemma term_reg {U : Wave} (u : Reg U) {s : ℝ} (hs : 0<s) (a : Bool) (r : ℝ) (N : ℂ) :
    Reg (fun t : ℝ => N * exp (speed a*r*t) * U (s*t)) :=
  (show Continuous (fun t : ℝ => N * exp (speed a*r*t)) by fun_prop).continuousOn.mul
    (u.comp (continuous_const.mul continuous_id).continuousOn (fun _ h => mul_neg_of_pos_of_neg hs h))

lemma mode_remainder (hp : Physical p P) (ha : p.α ≠ 0) (a : Bool) :
    ∃ A B C D : ℂ, Reg (rem P a p.l A B C D) ∧
      rem P a p.l A B C D =O[atBot] fun t : ℝ => t⁻¹ := by
  obtain ⟨A,B,C,D,j⟩ := ExchangeMode.physical hp ha (!a)
  refine ⟨conj A,conj B,conj C,conj D,?_,?_⟩
  · exact (hp.growth (!a)).1.star.sub
      ((continuous_const.mul continuous_ofReal).cexp.continuousOn.mul
        (((continuous_const.mul continuous_ofReal).add continuous_const).continuousOn.add
          ((regPow _).mul ((continuous_const.mul continuous_ofReal).add continuous_const).continuousOn)))
  obtain ⟨L,_,v⟩ := j.exists_pos
  apply IsBigO.of_bound L
  filter_upwards [v.bound,eventually_lt_atBot (0:ℝ)] with t b ht
  have z : conj (Bulk.power (ix (-p.l)) t) = Bulk.power (ix p.l) t := by
    have eq : ix p.l = conj (ix (-p.l)) := by simp [ix]
    rw [Bulk.power,Bulk.power,eq,cpow_conj _ _
      (by rw [arg_ofReal_of_nonneg (neg_nonneg.mpr ht.le)];exact Real.pi_ne_zero.symm),conj_ofReal]
  have eq : conj (-I * Dyson.branchSign (!a)) = speed a := by
    cases a <;> simp [speed,Dyson.branchSign]
  apply le_trans (le_of_eq ?_) b
  conv => rhs; rw [← norm_conj]
  rw [map_sub,map_mul,← exp_conj,map_mul,eq,conj_ofReal,map_add,map_mul,z,map_add,map_mul,
    conj_ofReal,map_add,map_mul,conj_ofReal]
  rfl

lemma to_uniform {U : Wave} (u : Reg U) (b : U =O[atBot] fun t : ℝ => t⁻¹)
    {d : ℝ} (hd : 0<d) : ∃ C : ℝ, 0≤C ∧ ∀ t, t ≤ -d → ‖U t‖ * (-t) ≤ C := by
  obtain ⟨L,n,h⟩ := b.exists_pos
  obtain ⟨x,m⟩ := eventually_atBot.1 h.bound
  obtain ⟨B,g⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((u.mul continuous_ofReal.continuousOn).mono (show Icc x (-d) ⊆ Iio 0 from fun _ ht => ht.2.trans_lt (neg_neg_of_pos hd)))
  refine ⟨max L B,n.le.trans (le_max_left _ _),?_⟩
  intro t ht
  have l := ht.trans_lt (neg_neg_of_pos hd)
  rcases le_total t x with w|w
  · have y := m t w
    rw [norm_inv,Real.norm_eq_abs,abs_of_neg l,← div_eq_mul_inv] at y
    exact ((le_div_iff₀ (neg_pos.mpr l)).mp y).trans (le_max_left _ _)
  have v := g t ⟨w,ht⟩
  rw [Pi.mul_apply,norm_mul,norm_real,Real.norm_eq_abs,abs_of_neg l] at v
  exact v.trans (le_max_right _ _)

structure Scales (y : ℝ → ℝ) (N : Wave) : Prop where
  limits : Tendsto y pos0 (𝓝 (y 0)) ∧ Tendsto N pos0 (𝓝 (N 0))
  band : ∃ d B : ℝ, 0<d ∧ ∀ q, d≤y q ∧ y q≤B ∧ ‖N q‖≤B

variable (h : Scales y N) (dr : Tendsto r pos0 (𝓝 (r 0)))
include h
lemma Scales.pos (q : ℝ) : 0<y q := by
  obtain ⟨_,_,b,m⟩ := h.band
  exact b.trans_le (m q).1

include dr
lemma scaled_point {U : Wave} (u : Reg U) (a : Bool) {t : ℝ} (ht : t<0) :
    Tendsto (fun q => N q * exp (speed a*r q*t) * U (y q*t)) pos0
      (𝓝 (N 0 * exp (speed a*r 0*t) * U (y 0*t))) :=
  (h.limits.2.mul ((((continuous_ofReal.continuousAt.tendsto.comp dr).const_mul
    (speed a)).mul_const (t:ℂ)).cexp)).mul
      ((u.continuousAt (Iio_mem_nhds (mul_neg_of_pos_of_neg (h.pos 0) ht))).tendsto.comp
        (h.limits.1.mul_const t))

lemma scaled_residue (hp : Physical p P) (a : Bool) {U : Wave} (u : Reg U)
    (b : U =O[atBot] fun t : ℝ => t⁻¹) :
    Matched p P a (fromCurrent (fun q t => N q * exp (speed a*r q*t) * U (y q*t))) := by
  obtain ⟨d,B,l,j⟩ := h.band
  obtain ⟨C,hC,f⟩ := to_uniform u b l
  apply residue_matched hp a (C:=B*(C/d))
  refine ⟨fun q => term_reg u (h.pos q) _ _ _,?_,fun _ ht => scaled_point h dr u a (ExchangeAbel.neg ht)⟩
  intro q t ht
  have z := f (y q*t) (by nlinarith [(j q).1,h.pos q])
  rw [norm_mul,norm_mul,mul_assoc (speed a),← ofReal_mul,speed_im,mul_one,mul_assoc]
  refine mul_le_mul (j q).2.2 ((le_div_iff₀ l).mpr ?_) (mul_nonneg (norm_nonneg _) (neg_pos.mpr (ExchangeAbel.neg ht)).le)
    ((norm_nonneg _).trans (j q).2.2)
  apply le_trans _ z
  rw [mul_assoc,show -(y q*t) = -t*y q by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (j q).1 (neg_pos.mpr (ExchangeAbel.neg ht)).le) (norm_nonneg _)

lemma leg_final (hp : Physical p P) (a : Bool) :
    FinalTime (fun q => leg P a (r q) (y q) (N q)) := by
  obtain ⟨d,B,l,f⟩ := h.band
  have g : 0<B := (h.pos 0).trans_le (f 0).2.1
  obtain ⟨C,_,c⟩ := local_bound hp (!a) g
  have u : Reg (fun t => conj (P (!a) t)) := (hp.growth (!a)).1.star
  apply finalTime (X:=fun q t => N q * exp (speed a*r q*t) * conj (P (!a) (y q*t))) (C:=B*C)
  · intro q; exact term_reg u (h.pos q) _ _ _
  · intro q t ht
    rw [norm_mul,norm_mul,mul_assoc (speed a),← ofReal_mul,speed_im,mul_one,norm_conj]
    exact mul_le_mul (f q).2.2 (c _ (mul_neg_of_pos_of_neg (h.pos q) ht.2)
      (by nlinarith [ht.1,(f q).2.1,h.pos q])) (norm_nonneg _) g.le
  · exact fun _ ht => scaled_point h dr u a ht.2
end MWZ.ExchangeCarrier
