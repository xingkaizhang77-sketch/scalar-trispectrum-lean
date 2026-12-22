module
public import MWZ.ExchangeAbelPast
/-! Past Green identity. The boundary Wronskian tends to zero
because its derivative is integrable and its primitive has zero
increment over every fixed unit interval at early times. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeAbel

lemma limit_deriv {F G : Wave} {l : ℂ}
    (hf : Tendsto F atBot (𝓝 0)) (hg : Tendsto G atBot (𝓝 l)) (r : Reg G)
    (d : ∀ x, x<0 → HasDerivAt F (G x) x) : l=0 := by
  have a := tendsto_atBot_add_const_right atBot (1:ℝ) tendsto_id
  have b : Tendsto (fun x : ℝ => F (x+1)-F x) atBot (𝓝 l) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨z,hz⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hg (ε/2) (half_pos hε))
    filter_upwards [a.eventually (eventually_le_atBot z),a.eventually (eventually_lt_atBot 0)] with x tx tx'
    have t : x+1<0 := tx'
    have c : x+1≤z := tx
    have h : IntervalIntegrable G volume x (x+1) :=
      (r.mono (negInterval (by linarith : x<0) t)).intervalIntegrable
    have v : ‖∫ s in x..x+1, G s - l‖ ≤ ε/2*|(x+1)-x| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      rw [uIoc_of_le (le_add_of_nonneg_right zero_le_one)] at hs
      exact (le_of_lt (by simpa only [dist_eq_norm] using hz s (hs.2.trans c)))
    rw [intervalIntegral.integral_sub h intervalIntegrable_const,
      intervalIntegral.integral_const,intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy => d y (negInterval (by linarith : x<0) t hy)) h,add_sub_cancel_left,
      one_smul,abs_one,mul_one] at v
    exact (dist_eq_norm _ _).trans_lt (v.trans_lt (half_lt_self hε))
  simpa using tendsto_nhds_unique b ((hf.comp a).sub hf)

variable {q D z w : ℂ} {x : ℝ} {U V B : Wave} {n : ℕ}

def flux (n : ℕ) (z w : ℂ) (U V : Wave) (x : ℝ) :=
  pw n z w x * (V x - ((n:ℂ)+z+w*x)*U x/x)/(x:ℂ)^2

def low (n : ℕ) (z D : ℂ) :=
  ((n:ℂ)+z)*((n:ℂ)+z-3)+D*(3-D)

def mid (n : ℕ) (z w : ℂ) :=
  2*w*((n:ℂ)+z-1)

lemma pw_diff (hx : x<0) (n : ℕ) (z w : ℂ) :
    HasDerivAt (pw n z w) (pw n z w x * ((n:ℂ)+z+w*x)/x) x := by
  apply ((((dreal x).pow n).mul (power_deriv z x hx)).mul
    (((dreal x).const_mul w).cexp)).congr_deriv
  simp only [pw,Pi.mul_apply,Pi.pow_apply]
  cases n with
  | zero => field_simp [ofReal_ne_zero.mpr hx.ne]; ring
  | succ n => simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ];field_simp [ofReal_ne_zero.mpr hx.ne]

def source (n : ℕ) (z w q D : ℂ) (U B : Wave) (x : ℝ) :=
  entry n z w B x - low n z D * entry n z w U x -
    mid n z w * entry (n+1) z w U x - (q^2+w^2) * entry (n+2) z w U x

structure Equation (q D : ℂ) (U V B : Wave) : Prop where
  first : ∀ x : ℝ, x<0 → HasDerivAt U (V x) x
  second : ∀ x : ℝ, x<0 → HasDerivAt V
    ((B x+2*x*V x-potential q D x*U x)/(x:ℂ)^2) x

lemma flux_diff (a : Equation q D U V B) (hx : x<0) (n : ℕ) (z w : ℂ) :
    HasDerivAt (flux n z w U V) (source n z w q D U B x) x := by
  have m := ofReal_ne_zero.mpr hx.ne
  apply (((pw_diff hx n z w).mul ((a.second x hx).sub
    (((((dreal x).const_mul w).const_add ((n:ℂ)+z)).mul (a.first x hx)).div (dreal x) m))).div
    ((dreal x).pow 2) (pow_ne_zero 2 m)).congr_deriv
  simp only [potential,source,entry,pw,low,mid,pow_add,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,Pi.div_apply]
  field_simp
  ring

def corr (n : ℕ) (z w : ℂ) (U : Wave) (x : ℝ) :=
   2*((n:ℂ)+z-1)*(pw n z w x * U x/(x:ℂ)^3) +
   2*w*(pw n z w x * U x/(x:ℂ)^2)

lemma primitive (a : Equation q D U V B) (hx : x<0) (n : ℕ) (z w : ℂ) :
    HasDerivAt (fun t => pw n z w t * U t / (t:ℂ)^2)
      (flux n z w U V x + corr n z w U x) x := by
  apply (((pw_diff hx n z w).mul (a.first x hx)).div ((dreal x).pow 2)
    (pow_ne_zero 2 (ofReal_ne_zero.mpr hx.ne))).congr_deriv
  simp only [flux,corr,Pi.mul_apply,Pi.pow_apply]
  field_simp [ofReal_ne_zero.mpr hx.ne]
  ring

theorem green {r C : ℝ} (a : Equation q D U V B) (h : Growth U r C)
    (hw : 0<w.re) (i : IntegrableOn (entry n z w B) (Iic (-1))) :
    moment n z w B - low n z D * moment n z w U - mid n z w * moment (n+1) z w U -
      (q^2+w^2) * moment (n+2) z w U = flux n z w U V (-1) := by
  have e := (h.integrable n z hw).const_mul (low n z D)
  have f := (h.integrable (n+1) z hw).const_mul (mid n z w)
  have g := (h.integrable (n+2) z hw).const_mul (q^2+w^2)
  have j : IntegrableOn (source n z w q D U B) (Iic (-1)) := ((i.sub e).sub f).sub g
  have u := intervalIntegral_tendsto_integral_Iic (-1:ℝ) j (tendsto_id (x := atBot))
  have d : Tendsto (flux n z w U V) atBot
      (𝓝 (flux n z w U V (-1) - ∫ t in Iic (-1:ℝ), source n z w q D U B t)) := by
    apply (u.const_sub (flux n z w U V (-1))).congr'
    filter_upwards [eventually_le_atBot (-1:ℝ)] with x hx
    have c : uIcc x (-1) ⊆ Iic (-1) := by rw [uIcc_of_le hx]; exact Icc_subset_Iic_self
    rw [id_eq,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun _ hy => flux_diff a (neg (c hy)) n z w)
      (intervalIntegrable_iff.mpr (j.mono_set (uIoc_subset_uIcc.trans c))),sub_sub_cancel]
  have b : Tendsto (corr n z w U) atBot (𝓝 0) := by
    unfold corr
    simpa only [mul_zero,add_zero] using
      ((h.decay n 3 z hw).const_mul (2*((n:ℂ)+z-1))).add ((h.decay n 2 z hw).const_mul (2*w))
  have m := d.add b
  rw [add_zero] at m
  have s (k : ℕ) : Reg (fun x => pw n z w x * U x/(x:ℂ)^k) :=
    ((cont_pw n z w).mul h.cont).div (continuous_ofReal.pow k).continuousOn
      fun _ hx => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp hx).ne)
  have cf : Reg (flux n z w U V) := fun _ hx =>
    (flux_diff a hx n z w).continuousAt.continuousWithinAt
  have cr : Reg (corr n z w U) := (continuousOn_const.mul (s 3)).add (continuousOn_const.mul (s 2))
  have l := limit_deriv (h.decay n 2 z hw) m (cf.add cr) (fun _ hx => primitive a hx n z w)
  rw [sub_eq_zero.mp l]
  simp only [source,moment]
  rw [integral_sub ((i.sub' e).sub' f) g,integral_sub (i.sub' e) f,integral_sub i e,
    integral_const_mul,integral_const_mul,integral_const_mul]
end MWZ.ExchangeAbel
