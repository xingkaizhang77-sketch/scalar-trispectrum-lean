module
public import MWZ.RimFilter
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late
open MWZ.Probe MWZ.Pure MWZ.LogPlane MWZ.Moving MWZ.Spectrum
variable {θ k r h x s l e a d : ℝ} {w W : Cutoffs} (ht : Allowed θ θ) (p : Model)
    (hk : 0<k) (hr : 0<r)

open MWZ.Moment (diff diff_lim)
variable (hp : 0<p.l) (hs : 0<s) (hh : 0<h) (hu : h≤1) (kr : k<r/h)
  (hx : 0<x) (hx' : x≤1) (z : Bool)

open MWZ.Wedge
variable {m : ℕ} (hm : 0<m)
lemma extrapolate (G : ℝ × ℝ → ℝ → ℂ) (D : ℝ × ℝ → ℝ) (n : ℕ)
    (pos : ∀ c : ℝ, 0<c → Tendsto (fun h => G h (c*D h)) Wedge.joint (𝓝 0))
    (van : Tendsto (fun h => Moment.diff (D h) (G h) n 0) Wedge.joint (𝓝 0)) :
    Tendsto (fun h => G h 0) Wedge.joint (𝓝 0) := by
  have p (j : ℕ) (c : ℝ) (hc : 0<c) :
      Tendsto (fun h => Moment.diff (D h) (G h) j (c*D h)) Wedge.joint (𝓝 0) := by
    induction j generalizing c with
    | zero => exact pos c hc
    | succ j ih =>
      simpa only [Moment.diff,add_mul,one_mul,sub_zero] using
        (ih c hc).sub (ih (c+1) (by positivity))
  induction n with
  | zero => exact van
  | succ n ih =>
    apply ih
    simpa only [Moment.diff,zero_add,one_mul,sub_add_cancel] using van.add (p n 1 one_pos)


lemma filter_diff (p : Model) (w h : ℝ) (G : ℝ → ℝ → ℂ) (n : ℕ) (d a : ℝ) :
    Moment.diff d (fun u => test p w (G u) h) n a =
      test p w (fun t => Moment.diff d (fun u => G u t) n a) h := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Moment.diff,ih,ih,← test_sub]
    rfl

include ht hp hk hr hs hm in
lemma small_step :
    Normal (fun x h => Moment.diff (x.1^(1/(m:ℝ)))
      (fun u => direct θ p k r s u x.2 h) (193*(39*m)+2) 0) := by
  obtain ⟨C,c,g⟩ := remainder ht p hk hr hp hs false (39*m)
  intro v hv
  let K := C*v⁻¹^33 / v^((9:ℝ)/2)
  have f := ((Moment.power_small (by norm_num : 0<(3:ℝ)/2)).const_mul K).comp Wedge.ht
  rw [mul_zero] at f
  apply squeeze_zero_norm' _ f
  filter_upwards [Wedge.start,Wedge.bt.eventually (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)),
    ((Spectrum.shrink hv).comp Wedge.ht).eventually (Ioo_mem_nhdsGT (div_pos hr hk)),
    ((Spectrum.shrink hv).comp Wedge.ht).eventually (Ioo_mem_nhdsGT one_pos),
    Wedge.ht.eventually (Ioo_mem_nhdsGT one_pos)] with X j u a b l
  have H := j.1
  have L : k<r/(v*X.1) := (lt_div_iff₀ a.1).mpr ((mul_comm k _).trans_lt ((lt_div_iff₀ hk).mp a.2))
  have d := Real.rpow_pos_of_pos H (1/(m:ℝ))
  have e := g a.1 b.2.le L (neg_pos.mpr u.2) (by linarith [u.1]) d
    (Real.rpow_le_one H.le l.2.le (by positivity))
  change _ ≤ K * X.1^((3:ℝ)/2)
  rw [norm_div,norm_cpow_eq_rpow_re_of_pos (mul_pos hv H),
    show ((9/2:ℂ)).re=(9:ℝ)/2 by norm_num,Real.mul_rpow hv.le H.le]
  apply (div_le_div_of_nonneg_right e (by positivity)).trans
  have Q : (X.1^(1/(m:ℝ)))^(39*m) = X.1^39 := by
    rw [mul_comm 39 m,pow_mul,← Real.rpow_mul_natCast H.le,one_div,
      inv_mul_cancel₀ (by positivity : (m:ℝ)≠0),Real.rpow_one]
  have U : X.1^((9:ℝ)/2)*X.1^((3:ℝ)/2)=X.1^6 := by
    rw [← Real.rpow_add H,show (9:ℝ)/2+3/2=↑(6:ℕ) by norm_num,Real.rpow_natCast]
  apply le_of_eq
  change C*((v*X.1)⁻¹^33*_) / _ = _
  rw [Q]
  unfold K
  field_simp
  rw [← U];ring

include ht hp hk hr hs hm in
lemma recover_tone (w : ℝ) (A : ℂ)
    (pos : ∀ c : ℝ, 0<c → Tendsto
      (fun x : ℝ × ℝ => test p w (direct θ p k r s (Moment.path m c x.1) x.2) x.1)
      joint (𝓝 A)) :
    Tendsto (Shore.inspect p w (direct θ p k r s 0)) joint (𝓝 A) := by
  let G := fun (x : ℝ × ℝ) d => test p w (direct θ p k r s d x.2) x.1 - A
  let D := fun x : ℝ × ℝ => x.1^(1/(m:ℝ))
  have P (c : ℝ) (hc : 0<c) : Tendsto (fun x => G x (c*D x)) joint (𝓝 0) := by
    simpa only [G,D,Moment.path,sub_self] using (pos c hc).sub_const A
  have v : Tendsto (fun x => Moment.diff (D x) (G x) (193*(39*m)+2) 0) joint (𝓝 0) := by
    apply (Normal.test p w (small_step ht p hk hr hp hs hm)).congr'
    filter_upwards with x
    unfold G
    rw [Moment.diff_sub,Moment.diff_fixed,sub_zero,filter_diff]
  have q := (extrapolate G D _ P v).add_const A
  simp only [G,zero_add,sub_add_cancel] at q
  exact q

end MWZ.Rim
