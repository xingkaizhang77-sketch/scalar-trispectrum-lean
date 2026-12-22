module
public import MWZ.MomentSix
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum

variable {D H : ℝ → ℝ} {n : ℕ} {C d k r s θ : ℝ}

/-- The auxiliary real rate will be removed before frequency separation.
This condition only concerns the step of the finite difference. -/
def Mesh (D : ℝ → ℝ) (n : ℕ) :=
  (∀ᶠ h in pos0, 0<D h) ∧ (∀ᶠ h in pos0, (D h)^n ≤ h^18)

lemma power_mesh (m : ℕ) (hm : 0<m) :
    Mesh (fun h => h ^ (1/(m:ℝ))) (18*m) := by
  constructor
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact Real.rpow_pos_of_pos (mem_Ioi.mp hh) _
  filter_upwards [self_mem_nhdsWithin] with h hh
  have t : 0≤h := (mem_Ioi.mp hh).le
  rw [mul_comm,pow_mul,← Real.rpow_mul_natCast t,
    one_div,inv_mul_cancel₀ (by positivity : (m:ℝ)≠0), Real.rpow_one]

lemma diff_div (f : ℝ → ℂ) (a : ℂ) (n : ℕ) (x : ℝ) :
    diff d (fun z => f z/a) n x = diff d f n x/a := by
  simpa only [div_eq_inv_mul] using diff_mul (d:=d) a⁻¹ f n x

lemma diff_sub (f g : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    diff d (fun z => f z-g z) n x = diff d f n x-diff d g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [diff,ih];abel

lemma diff_fixed (a : ℂ) (m : ℕ) (x : ℝ) :
    diff d (fun _ => a) (m+1) x = 0 := by
  induction m generalizing x with
  | zero => simp [diff]
  | succ m ih => rw [diff,ih,ih,sub_zero]

lemma small {F : ℝ → ℝ → ℂ} (c : 0≤C)
    (bound : ∀ᶠ h in pos0, ∀ {d : ℝ}, 0≤d →
      ‖diff d (F h) n 0‖ ≤ h⁻¹^12*((2*d)^n*C))
    (hd : Mesh D n) {a : ℝ} (ha : 0<a) :
    Tendsto (fun h : ℝ => diff (D h) (F (a*h)) n 0 / ((↑(a*h:ℝ):ℂ)^(9/2:ℂ))) pos0 (𝓝 0) := by
  have e : Tendsto (fun h : ℝ => h^((3:ℝ)/2)) pos0 (𝓝 0) := by
    simpa only [ContinuousWithinAt,id_eq,Real.zero_rpow (by norm_num : (3:ℝ)/2 ≠ 0)] using
      (continuousAt_id.rpow_const (p:=(3:ℝ)/2) (Or.inr (by norm_num : 0 ≤ (3:ℝ)/2)) :
        ContinuousAt (fun h : ℝ => h ^ ((3:ℝ)/2)) 0).continuousWithinAt (s:=Ioi 0)
  let K := a⁻¹^12 * ((2:ℝ)^n*C) / a^((9:ℝ)/2)
  have u := e.const_mul K
  rw [mul_zero] at u
  apply squeeze_zero_norm' _ u
  filter_upwards [(Spectrum.shrink ha).eventually bound,hd.1,hd.2,self_mem_nhdsWithin] with h f t m j
  have hh := mem_Ioi.mp j
  rw [norm_div,norm_cpow_eq_rpow_re_of_pos (mul_pos ha hh)]
  have z : ((9/2:ℂ)).re = (9:ℝ)/2 := by norm_num
  rw [z,Real.mul_rpow ha.le hh.le]
  apply (div_le_div_of_nonneg_right (f t.le) (by positivity)).trans
  rw [mul_pow 2]
  apply le_trans (b:=((a*h)⁻¹^12*(2^n*h^18*C))/(a^((9:ℝ)/2)*h^((9:ℝ)/2)))
  · gcongr
  have b : h^((9:ℝ)/2)*h^((3:ℝ)/2)=h^6 := by
    rw [← Real.rpow_add hh,show (9:ℝ)/2+3/2=↑(6:ℕ) by norm_num,Real.rpow_natCast]
  unfold K
  apply le_of_eq
  field_simp
  rw [← b]; ring

variable (W : Cutoffs) (ht : Allowed θ θ) (p : Model) (hk : 0<k) (hr : 0<r)
    (hp : 0<p.l) (hs : 0<s)
include ht hk hr hp hs in
theorem annihilate (hd : Mesh D n) (z : Bool) :
    Tendsto (fun h => diff (D h)
      (fun δ => Join.diff (fun v => reading W θ p k r s z v δ) h) n 0)
      pos0 (𝓝 0) := by
  obtain ⟨C,c,u⟩ := bound_reading W ht p hk hr n hp hs z
  have a := small c u hd (by norm_num : (0:ℝ)<4)
  have b := small c u hd one_pos
  have g := a.sub (b.const_mul (1/8:ℂ))
  simp only [one_mul,mul_zero,sub_zero] at g
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have f (δ : ℝ) := Join.normalize (fun v => reading W θ p k r s z v δ) 0 (mem_Ioi.mp hh)
  simp only [mul_zero,sub_zero] at f
  simp only [f,diff_sub,diff_mul,diff_div]

end MWZ.Moment

