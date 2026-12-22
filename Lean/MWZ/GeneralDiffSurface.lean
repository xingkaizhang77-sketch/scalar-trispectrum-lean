module
public import MWZ.GeneralDiffMesh
/-! The auxiliary value at zero is defined by a limit and used to
obtain uniformity of the future limit under removal of the switch. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.GeneralDiff
open MWZ.Window MWZ.Spectrum MWZ.ExchangeDiff


abbrev late := GeneralReal.value
def value (p : Model) (K : Mom) (u : ℝ) := limUnder pos0 (late p K u)
def R (p : Model) (K : Mom) (u e x : ℝ) :=
  if e=0 then limUnder pos0 (remainder (surface x) p K u)
  else remainder (surface x) p K u e

variable {d D A B u e x y : ℝ} {p : Model} {K : Mom} {M : ℕ}

lemma surface_bound (p : Model) (hd : 0<d) (hD : 0<D) (M : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ K, Config d D K → ∀ u, 0<u → u≤d/4 → ∀ x, 0<x → x≤1 →
      Positive (remainder (surface x) p K u) M C x := by
  obtain ⟨C,c,j⟩ := uniform_shift (Pure.allowed one_pos le_rfl) p hd hD M
  refine ⟨C,c,fun K g u hu sm x hx hx' => ?_⟩
  have b : -1≤(surface x).b := by rw [closing hx]; linarith
  intro a e ha he hm
  simpa only [closing hx,neg_neg] using j K g u hu sm _ b a e ha he hm

lemma R_zero (hp : Positive (remainder (surface x) p K u) 1 B x) (hb : 0≤B) :
    Tendsto (fun e => R p K u e x) pos0 (𝓝 (R p K u 0 x)) := by
  rw [R,ite_eq_left rfl]
  apply (first_bound hp hb).1.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [R,ite_eq_right (mem_Ioi.mp he).ne']

lemma closing_gap (hM : M=192*12+1) (ha : 0≤A) (hb : 0≤B) (hu : 0<u) (hu' : u≤1)
    (h : ∀ e, 0<e → e≤1 → GeneralReal.Report p K u e A)
    (j : ∀ x, 0<x → x≤1 → Positive (remainder (surface x) p K u) M B x)
    (f : ∀ x, 0<x → x≤1 → Tendsto (fun e => R p K u e x) pos0 (𝓝 (R p K u 0 x)))
    (he : 0≤e) (he' : e≤1/2) (hy : 0<y) (hyx : y≤x) (hxy : x≤2*y) (hx : x≤1) :
    ‖R p K u e x - R p K u e y‖ ≤ costBound M (A*2^23) B*x^((1:ℝ)/192) := by
  have px := hy.trans_le hyx
  have ly := hyx.trans hx
  have b (a : ℝ) (l : 0<a) (r : a≤1/2) :
      ‖R p K u a x - R p K u a y‖ ≤ costBound M (A*2^23) B*x^((1:ℝ)/192) := by
    simp only [R,ite_eq_right l.ne']
    refine shell_stable hM ha hb hu hu' hy hyx hxy hx ?_ (j x px hx) (j y hy ly) a l r
    intro v hv lv
    have q : -1≤(surface x).b := by rw [closing px];linarith
    have t : (surface x).b≤(surface y).b := by rw [closing px,closing hy];linarith
    simpa only [closing px,neg_neg,GeneralReal.past,remainder] using (h v hv lv).late _ _ q t
  rcases he.eq_or_lt with h|h
  · subst e
    apply le_of_tendsto ((f x px hx).sub (f y hy ly)).norm
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with a ha using b a ha.1 ha.2.le
  exact b e h he'

lemma zero_soft (p : Model) (hd : 0<d) (hD : 0<D) (X : ℝ → Mom)
    (cfg : ∀ᶠ s in pos0, Config d D (X s)) (x : ℝ) (hx : 0<x) (hx' : x≤1) :
    Tendsto (fun s => R p (X s) s 0 x) pos0 (𝓝 0) := by
  obtain ⟨B,b,j⟩ := surface_bound p hd hD 1
  obtain ⟨A,_,h⟩ := GeneralReal.estimate p hd hD
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have l : Tendsto (fun a : ℝ => B*(2*a/x^12)) pos0 (𝓝 0) := by
    simpa using (((show Tendsto (fun a : ℝ => a) pos0 (𝓝 0) from nhdsWithin_le_nhds).const_mul 2).div_const
      (x^12)).const_mul B
  obtain ⟨e,q,r⟩ := ((show ∀ᶠ e in pos0, e ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT one_pos).and
    (l.eventually (gt_mem_nhds (half_pos he)))).exists
  have v : Tendsto (fun s => A*Tilt.rate s e) pos0 (𝓝 0) := by
    simpa only [Tilt.rate,zero_pow (by decide : 2≠0),zero_div,mul_zero] using
      (((show Tendsto (fun s : ℝ => s) pos0 (𝓝 0) from nhdsWithin_le_nhds).pow 2).div_const
        (e^23)).const_mul A
  filter_upwards [cfg,Ioo_mem_nhdsGT (by positivity : 0<d/4),
    v.eventually (gt_mem_nhds (half_pos he))] with s g hs ht
  have m := (first_bound (j _ g s hs.1 hs.2.le x hx hx') b).2 e q.1 q.2.le
  have a : ‖remainder (surface x) p (X s) s e‖ ≤ A*Tilt.rate s e :=
    (h _ g.1 s hs.1 e q.1 q.2.le).bound _
  rw [dist_zero_right,R,ite_eq_left rfl]
  exact lt_of_le_of_lt (norm_le_norm_sub_add _ _) (by
    exact (add_lt_add (m.trans_lt r) (a.trans_lt ht)).trans_eq (add_halves ε))

end MWZ.GeneralDiff
