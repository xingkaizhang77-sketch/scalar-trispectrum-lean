module
public import MWZ.ExchangeCarrierPhysical
public import MWZ.ExchangeModeSeriesNext
/-! The mixed hard leg through order minus two.  The extra inverse
powers control two external time derivatives in the quartic vertex. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCarrier
open MWZ.Window (Model)
open MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeLate
open Clock.Bulk.SoftRetarded (power_scaled)

variable {p : Model} {P : Bool → Wave} {a : Bool} {r y : ℝ → ℝ} {N : Wave} {j : ℕ}

def jet (a : Bool) (z A : ℂ) (n : ℕ) (t : ℝ) :=
  exp (speed a*t) * A * Bulk.power z t * (t:ℂ)^n/(t:ℂ)^2

lemma jet_reg (a : Bool) (z A : ℂ) (n : ℕ) : Reg (jet a z A n) :=
  ((((continuous_const.mul continuous_ofReal).cexp.mul continuous_const).continuousOn.mul
    (regPow z)).mul (continuous_ofReal.pow _).continuousOn).div
      (continuous_ofReal.pow _).continuousOn (fun _ ht => pow_ne_zero _ (ofReal_ne_zero.mpr
        (mem_Iio.mp ht).ne))

def series (a : Bool) (l : ℝ) (A B C D E F G H : ℂ) : Wave :=
  (jet a 0 A 3 + jet a 0 B 2 + (jet a (ix l) C 3 + jet a (ix l) D 2)) +
  (jet a 0 E 1 + jet a (ix l) F 1 + (jet a 0 G 0 + jet a (ix l) H 0))

lemma series_reg (a : Bool) (l : ℝ) (A B C D E F G H : ℂ) : Reg (series a l A B C D E F G H) := by
  unfold series
  repeat' first | apply ContinuousOn.add | apply jet_reg

set_option maxHeartbeats 1000000 in
lemma conjugate_jet (hp : Physical p P) (ha : p.α ≠ 0) (a : Bool) :
    ∃ A B C D E F G H : ℂ, (fun t => conj (P (!a) t) - series a p.l A B C D E F G H t)
      =O[atBot] fun t : ℝ => (t^3)⁻¹ := by
  obtain ⟨A,B,C,D,E,F,G,H,h⟩ := ExchangeMode.physical_third hp ha (!a)
  refine ⟨conj A,conj B,conj C,conj D,conj E,conj F,conj G,conj H,?_⟩
  obtain ⟨L,_,v⟩ := h.exists_pos
  apply IsBigO.of_bound L
  filter_upwards [v.bound,eventually_lt_atBot (0:ℝ)] with t b ht
  have hn := ofReal_ne_zero.mpr ht.ne
  have z : conj (Bulk.power (ix (-p.l)) t) = Bulk.power (ix p.l) t := by
    have eq : ix p.l = conj (ix (-p.l)) := by simp [ix]
    rw [Bulk.power,Bulk.power,eq,cpow_conj _ _
      (by rw [arg_ofReal_of_nonneg (neg_nonneg.mpr ht.le)];exact Real.pi_ne_zero.symm),conj_ofReal]
  have eq : conj (-I * Dyson.branchSign (!a)) = speed a := by
    cases a <;> simp [speed,Dyson.branchSign]
  apply le_trans (le_of_eq ?_) b
  conv => rhs; rw [← norm_conj]
  rw [map_sub,map_mul,← exp_conj,map_mul,eq,conj_ofReal]
  congr 2
  simp only [series,Pi.add_apply,jet,map_add,map_div₀,map_pow,conj_ofReal,map_mul,z,
    show Bulk.power 0 t=1 by simp [Bulk.power]]
  field_simp
  ring

lemma degree_two {U : Wave} (h : U =O[atBot] fun t : ℝ => (t^3)⁻¹) (hj : j≤2) :
    (fun t : ℝ => U t*(t:ℂ)^j) =O[atBot] fun t : ℝ => t⁻¹ := by
  obtain ⟨C,n,b⟩ := h.exists_pos
  apply IsBigO.of_bound C
  filter_upwards [b.bound,eventually_le_atBot (-1:ℝ)] with t g ht
  have v : 1 ≤ ‖t‖ := by rw [Real.norm_eq_abs,abs_of_neg (by linarith : t<0)]; linarith
  have l : 0 < ‖t‖ := by linarith
  rw [norm_mul,norm_pow,norm_real,norm_inv]
  rw [norm_inv,norm_pow] at g
  apply (mul_le_mul g (pow_le_pow_right₀ v hj) (by positivity) (by positivity)).trans_eq
  field_simp

lemma Scales.divide (h : Scales y N) (j : ℕ) : Scales y (fun q => N q/(y q:ℂ)^j) := by
  obtain ⟨d,B,l,b⟩ := h.band
  have u : Tendsto (fun q => (y q:ℂ)) pos0 (𝓝 (y 0:ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.comp h.limits.1
  refine ⟨⟨h.limits.1,h.limits.2.div (u.pow j) (pow_ne_zero _ (ofReal_ne_zero.mpr (h.pos 0).ne'))⟩,
    d,max B (B/d^j),l,?_⟩
  intro q
  refine ⟨(b q).1,(b q).2.1.trans (le_max_left _ _),le_trans ?_ (le_max_right _ _)⟩
  rw [norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos (h.pos q)]
  exact div_le_div₀ ((norm_nonneg _).trans (b q).2.2) (b q).2.2 (by positivity)
    (pow_le_pow_left₀ l.le (b q).1 j)

end MWZ.ExchangeCarrier
