module
public import MWZ.LogPlaneBend
public import Mathlib.Analysis.ODE.Gronwall
/- Verify the complex free equation and control growth in a small angular sector at the past endpoint. -/
open Complex Set Filter Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.LogPlane
variable {k m : ℝ} {u du : Wave}

theorem eqn (h : Free k (Δ m) u du) (z : ℂ) :
    HasDerivAt (continueMode k m u du)
      (act (V k m z) (continueMode k m u du z)) z := by
  let f := continueMode k m u du
  have df : Differentiable ℂ f := holomorphic (entire_V k m) _
  have e : Differentiable ℂ (fun z => act (V k m z) (f z)) := by
    have v := entire_V k m
    unfold act
    fun_prop
  have A : AnalyticOnNhd ℂ (_root_.deriv f) univ :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr df).deriv
  have B := Complex.analyticOnNhd_univ_iff_differentiable.mpr e
  have l : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)),?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using (mem_Ioi.mp ht).ne'
  have id : _root_.deriv f = fun x => act (V k m x) (f x) := by
    apply A.eq_of_frequently_eq B (l.frequently (Eventually.of_forall ?_).frequently)
    intro t
    have q := (df t).hasDerivAt.scomp t (dreal t)
    have v : f ∘ Complex.ofReal = dataAt u du := funext (continue_real h)
    rw [v,one_smul] at q
    have r : f t = dataAt u du t := continue_real h t
    exact (q.unique (data_deriv h t)).trans (by rw [r])
  exact (df z).hasDerivAt.congr_deriv (congrFun id z)

def unitState (R : ℝ) (u : State) : State := (u.1,u.2/(R:ℂ))
def boundRate (k m : ℝ) := 4 + ‖(k:ℂ)‖^2 + ‖Δ m * (3-Δ m)‖
lemma boundRate_ge (k m : ℝ) : 1 ≤ boundRate k m := by
  unfold boundRate
  linarith [sq_nonneg ‖(k:ℂ)‖,norm_nonneg (Δ m * (3-Δ m))]

lemma V_bound (k m : ℝ) {z : ℂ} {R : ℝ} (r : 1 ≤ R) (l : ‖eta z‖ = R) :
    ‖V k m z‖ ≤ (‖(k:ℂ)‖^2 + ‖Δ m * (3-Δ m)‖)*R^2 := by
  unfold V
  apply (norm_add_le _ _).trans
  rw [norm_pow,norm_mul,l,mul_pow,add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ r))

lemma scaled (k m : ℝ) {z : ℂ} {R : ℝ} (r : 1 ≤ R) (l : ‖eta z‖ = R) (u : State) :
    ‖unitState R (act (V k m z) u)‖ ≤ (boundRate k m * R)*‖unitState R u‖ := by
  have a : 0 < R := zero_lt_one.trans_le r
  have t : ‖(R:ℂ)‖ = R := by simp [abs_of_pos a]
  have i : ‖u.1‖ ≤ ‖unitState R u‖ := norm_fst_le (unitState R u)
  have j : ‖u.2‖ ≤ ‖unitState R u‖*R := by
    have y := norm_snd_le (unitState R u)
    simpa only [unitState,norm_div,t,div_le_iff₀ a] using y
  rw [Prod.norm_def,max_le_iff]
  change ‖u.2‖ ≤ _ ∧ ‖(3*u.2-V k m z*u.1)/(R:ℂ)‖ ≤ _
  constructor
  · rw [mul_assoc,mul_comm R]
    exact j.trans (le_mul_of_one_le_left (by positivity) (boundRate_ge _ _))
  rw [norm_div,t,div_le_iff₀ a]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,show ‖(3:ℂ)‖ = 3 by norm_num]
  apply (add_le_add (mul_le_mul_of_nonneg_left j (by norm_num : (0:ℝ)≤3))
    (mul_le_mul (V_bound k m r l) i (norm_nonneg _) (by positivity))).trans
  have u₁ := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ ‖unitState R u‖*R)
  unfold boundRate
  nlinarith [show 0 ≤ ‖unitState R u‖*R by positivity]

lemma radius (x y : ℝ) : ‖eta (x+y*I)‖ = Real.exp x := by
  rw [eta,norm_neg,norm_exp]
  simp

theorem sector (h : Free k (Δ m) u du) (x θ : ℝ) (hx : 1 ≤ Real.exp x) :
    ‖continueMode k m u du (x+θ*I) |>.1‖ ≤
      ‖unitState (Real.exp x) (dataAt u du x)‖ *
        Real.exp (|θ| * (boundRate k m * Real.exp x)) := by
  let R := Real.exp x
  let a := (θ:ℂ)*I
  let z := fun t : ℝ => (x:ℂ)+(t:ℂ)*a
  let F := fun t => continueMode k m u du (z t)
  let D := fun t => act (V k m (z t)) (F t)
  let A := fun t => unitState R (F t)
  let B := fun t => a • unitState R (D t)
  have der (t : ℝ) : HasDerivAt A (B t) t := by
    have r : HasDerivAt z a t := by simpa [z] using ((dreal t).mul_const a).const_add (x:ℂ)
    have v : HasDerivAt F (a • D t) t := (eqn h (z t)).scomp t r
    have v1 : HasDerivAt (fun x => (F x).1) (a*(D t).1) t := v.fst
    have v2 : HasDerivAt (fun x => (F x).2) (a*(D t).2) t := v.snd
    apply (HasDerivAt.prodMk v1 (v2.div_const (R:ℂ))).congr_deriv
    simp [B,unitState,mul_div_assoc]
  have c := continuous_iff_continuousAt.mpr fun t => (der t).continuousAt
  have b (t : ℝ) (_ : t ∈ Ico (0:ℝ) 1) : ‖B t‖ ≤ |θ| * (boundRate k m * R) * ‖A t‖ + 0 := by
    have l : ‖eta (z t)‖ = R := by
      rw [show z t = (x:ℂ)+↑(t*θ)*I by simp [z,a,mul_assoc],radius]
    unfold B
    rw [norm_smul,show ‖a‖ = |θ| by simp [a],add_zero,mul_assoc]
    exact mul_le_mul_of_nonneg_left (scaled k m hx l (F t)) (abs_nonneg _)
  have bound := norm_le_gronwallBound_of_norm_deriv_right_le c.continuousOn
    (fun t _ => (der t).hasDerivWithinAt) (le_refl ‖A 0‖) b 1 (right_mem_Icc.mpr zero_le_one)
  rw [gronwallBound_ε0,sub_zero,mul_one] at bound
  have j := (norm_fst_le (A 1)).trans bound
  simp only [A,F,z,a,ofReal_one,one_mul,ofReal_zero,zero_mul,add_zero,continue_real h] at j
  exact j

open Clock.BD.Schlafli

lemma past_bound {f : Wave} {c : ℂ} (k : ℝ)
    (h : Tendsto (fun t : ℝ => f t/t * exp (ix k*t)) atBot (𝓝 c)) :
    ∀ᶠ (x : ℝ) in atTop, ‖f (time x)‖ ≤ (‖c‖+1)*Real.exp x := by
  have p : Tendsto time atTop atBot := tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop
  filter_upwards [p.eventually (h.norm.eventually (gt_mem_nhds (lt_add_one _)))] with x hx
  have n : ‖exp (ix k*(time x:ℂ))‖ = 1 := by rw [norm_exp]; simp [ix]
  change ‖f (time x)/(time x:ℂ) * exp (ix k*time x)‖ < ‖c‖+1 at hx
  rw [norm_mul,n,norm_div,mul_one,show ‖(time x:ℂ)‖ = Real.exp x by simp [time],
    div_lt_iff₀ (Real.exp_pos _)] at hx
  exact hx.le

lemma data_norm (u du : Wave) (x : ℝ) :
    ‖unitState (Real.exp x) (dataAt u du x)‖ = max ‖u (time x)‖ ‖du (time x)‖ := by
  simp only [Prod.norm_def,unitState,dataAt,norm_div,norm_mul,
    show ‖(time x:ℂ)‖ = Real.exp x by simp [time],
    show ‖(Real.exp x:ℂ)‖ = Real.exp x by simp]
  rw [mul_div_cancel_left₀ _ (Real.exp_pos x).ne']

def bdSize (k : ℝ) := max (‖incomingNorm k‖+1) (‖-ix k * incomingNorm k‖+1)
lemma bd_pos (k : ℝ) : 0 < bdSize k := lt_max_of_lt_left (by positivity)

theorem both (hk : 0 < k) (hm : m ≠ 0) :
    ∀ᶠ (x : ℝ) in atTop, ∀ θ : ℝ, max ‖pos k m (x+θ*I)‖ ‖neg k m (x+θ*I)‖ ≤
      bdSize k * Real.exp x * Real.exp (|θ| * (boundRate k m * Real.exp x)) := by
  let H := vacuum hk hm
  filter_upwards [past_bound k H.field,past_bound k H.velocity,eventually_ge_atTop (0:ℝ)] with x hx dx h
  intro θ
  have a := Real.one_le_exp_iff.mpr h
  have t : max ‖H.u (time x)‖ ‖H.du (time x)‖ ≤ bdSize k*Real.exp x := by
    unfold bdSize
    rw [max_mul_of_nonneg _ _ (Real.exp_pos _).le]
    exact max_le_max hx dx
  rw [max_le_iff]
  constructor
  · apply (sector H.free x θ a).trans
    rw [data_norm]
    exact mul_le_mul_of_nonneg_right t (Real.exp_pos _).le
  · unfold neg
    rw [norm_mul,norm_neg,norm_I,one_mul]
    apply (sector H.negative x θ a).trans
    rw [data_norm]
    simp only [Vacuum.v,Vacuum.dv,norm_mul,norm_I,one_mul,norm_conj]
    exact mul_le_mul_of_nonneg_right t (Real.exp_pos _).le

theorem damped (hk : 0 < k) (hm : m ≠ 0) {e : ℝ} (he : 0 < e) :
    ∀ᶠ (x : ℝ) in atTop, ∀ θ : ℝ, |θ| * boundRate k m ≤ e/4 → 1/2 ≤ Real.cos θ →
      let z := (x:ℂ)+θ*I
      ‖exp (e*eta z)‖ * max ‖pos k m z‖ ‖neg k m z‖ ≤
        bdSize k * Real.exp x * Real.exp (-(e/4)*Real.exp x) := by
  filter_upwards [both hk hm] with x hx
  intro θ hθ h
  dsimp only
  apply (mul_le_mul_of_nonneg_left (hx θ) (norm_nonneg _)).trans
  rw [norm_exp,mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (bd_pos _) (Real.exp_pos _)).le
  rw [Real.exp_le_exp,show ((e:ℂ)*eta (x+θ*I)).re = -e * Real.exp x * Real.cos θ by
    simp [eta,exp_re]; ring]
  have j := mul_le_mul_of_nonneg_right hθ (Real.exp_pos x).le
  have u := mul_le_mul_of_nonneg_left h (mul_pos he (Real.exp_pos x)).le
  nlinarith

def envelope (k m : ℝ) (z : ℂ) :=
  max ‖pos k m z‖ ‖neg k m z‖

/-- A fixed nonzero interval of angles. The early-time bound holds uniformly
within that interval, for either frequency and with arbitrary fixed powers. -/
theorem vanishing (hk : 0 < k) (hm : m ≠ 0) {e : ℝ} (he : 0 < e) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ (x : ℝ) in atTop,
      ∀ θ : ℝ, |θ| < c →
        let z := (x:ℂ)+θ*I
        (Real.exp x)^n * (‖exp (e*eta z)‖ * envelope k m z) < ε := by
  have j : ∀ᶠ θ : ℝ in 𝓝 0, |θ| * boundRate k m ≤ e/4 ∧ 1/2 ≤ Real.cos θ := by
    have u := ((continuous_abs.mul continuous_const).tendsto (0:ℝ) :
      Tendsto (fun y => |y| * boundRate k m) (𝓝 0) (𝓝 (|0| * boundRate k m)))
    exact (u.eventually (ge_mem_nhds (by simp;positivity))).and
      ((Real.continuous_cos.tendsto 0).eventually (le_mem_nhds (by norm_num)))
  obtain ⟨c,hc,b⟩ := Metric.mem_nhds_iff.mp j
  refine ⟨c,hc,fun ε hε => ?_⟩
  have d : Tendsto (fun x => bdSize k * ((Real.exp x)^(n+1) *
      Real.exp (-(e/4)*Real.exp x))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast,mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(n+1:ℕ)) (e/4)
        (by positivity)).comp Real.tendsto_exp_atTop).const_mul (bdSize k)
  filter_upwards [d.eventually (gt_mem_nhds hε),damped hk hm he] with x hx u
  intro θ hθ
  have p : |θ| * boundRate k m ≤ e/4 ∧ 1/2 ≤ Real.cos θ :=
    b (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hθ)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (u θ p.1 p.2) (pow_nonneg (Real.exp_pos x).le n))
  rw [show (Real.exp x)^n * (bdSize k * Real.exp x * Real.exp (-(e/4)*Real.exp x)) =
    bdSize k * ((Real.exp x)^(n+1)*Real.exp (-(e/4)*Real.exp x)) by ring]
  exact hx

/-- Uniform vanishing for a connecting arc with any one heavy leg and any remaining
factor of at most polynomial growth. The angular bound is independent of the radius. -/
theorem arc (hk : 0 < k) (hm : m ≠ 0) {e : ℝ} (he : 0 < e) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (W : ℝ → ℝ → ℂ) (H : ℂ → ℂ) (β : ℝ → ℝ) (C : ℝ),
    (∀ z, ‖H z‖ ≤ envelope k m z) → 0 < C →
    (∀ᶠ x in atTop, |β x| ≤ c ∧ ∀ θ ∈ uIcc 0 (β x), ‖W x θ‖ ≤ C*(Real.exp x)^n) →
    Tendsto (fun x => ∫ θ in (0:ℝ)..β x,
      W x θ * (exp (e*eta (x+θ*I)) * H (x+θ*I))) atTop (𝓝 0) := by
  obtain ⟨c,hc,v⟩ := vanishing hk hm he n
  refine ⟨c/2,by positivity,fun W H β C hH hC hW => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d := ε/(2*C*(c/2))
  have hd : 0<d := by unfold d; positivity
  filter_upwards [v d hd,hW] with x hx j
  rw [dist_zero_right]
  apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := C*d) ?_)
  · rw [sub_zero]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left j.1 (mul_pos hC hd).le)
    rw [show C*d*(c/2) = ε/2 by unfold d; field_simp]
    linarith
  · intro y hy
    have t := uIoc_subset_uIcc hy
    have f : |y| < c := by
      rcases mem_uIcc.mp t with h|h
      · rw [abs_of_nonneg h.1]
        linarith [j.1,le_abs_self (β x),h.2]
      · rw [abs_of_nonpos h.2]
        linarith [j.1,neg_le_abs (β x),h.1]
    rw [norm_mul,norm_mul]
    apply (mul_le_mul (j.2 y t) (mul_le_mul_of_nonneg_left (hH _) (norm_nonneg _))
      (by positivity) (by positivity)).trans
    rw [mul_assoc C]
    exact (mul_le_mul_of_nonneg_left (hx y f).le hC.le)


end MWZ.LogPlane
