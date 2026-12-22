module
public import MWZ.RimAmplify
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

open MWZ.Wedge MWZ.Late
variable {m : ℕ} (hm : 0<m)
def along (p : Model) (m : ℕ) (F : ℝ → ℝ → ℝ → ℂ) (L B : ℝ → ℝ → ℂ) (A : Amps) :=
  ∀ c : ℝ, 0<c → Tendsto (fun x : ℝ × ℝ =>
    Shore.cut (F (Moment.path m c x.1)) (L (Moment.path m c x.1)) (B (Moment.path m c x.1)) x /
      (x.1:ℂ)^(9/2:ℂ) - Wedge.synthesis p A x.1) joint (𝓝 0)

variable {F : ℝ → ℝ → ℝ → ℂ} {L B : ℝ → ℝ → ℂ} {A : Amps}
def waveFn (p : Model) (A : Amps) (h : ℝ) :=
  (h:ℂ)^(9/2:ℂ) * Wedge.synthesis p A h

lemma along.compare (u : along p m F L B A) {c : ℝ} (hc : 0<c) :
    Normal (fun x h =>
      Shore.cut (F (Moment.path m c x.1)) (L (Moment.path m c x.1)) (B (Moment.path m c x.1)) (h,x.2)
        - waveFn p A h) := by
  intro v hv
  have j := Real.rpow_pos_of_pos hv (1/(m:ℝ))
  apply ((u (c/v^(1/(m:ℝ))) (by positivity)).comp (Wedge.dilation hv)).congr'
  filter_upwards [Wedge.start] with x hx
  have z : Moment.path m (c/v^(1/(m:ℝ))) (v*x.1) = Moment.path m c x.1 := by
    rw [Moment.path,Moment.path,Real.mul_rpow hv.le hx.1.le,← mul_assoc,div_mul_cancel₀ _ j.ne']
  have N : ((↑(v*x.1 : ℝ):ℂ)^(9/2:ℂ)) ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (mul_pos hv hx.1).ne'))
  simp only [Function.comp_apply,z,waveFn,sub_div,mul_div_cancel_left₀ _ N]

lemma along.test_limit (u : along p m F L B A) (w : ℝ) {c : ℝ} (hc : 0<c) :
    Tendsto (fun x : ℝ × ℝ => test p w (F (Moment.path m c x.1) x.2) x.1) joint
      (𝓝 (Wedge.group p A w)) := by
  have t : Tendsto (Join.measured p w (waveFn p A)) pos0 (𝓝 (Wedge.group p A w)) := by
    apply Wedge.extract p A w (waveFn p A) 0
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    have l : (h:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr
      (Or.inl (ofReal_ne_zero.mpr (mem_Ioi.mp hh).ne'))
    simp only [waveFn,mul_zero,sub_zero,mul_div_cancel_left₀ _ l,sub_self]
  have v := (Normal.test p w (along.compare p u hc)).add (Strip.stable w (t.comp Wedge.ht))
  rw [zero_add] at v
  apply v.congr'
  filter_upwards [Wedge.start] with x hx
  let d := Moment.path m c x.1
  change test p w (fun h => Shore.cut (F d) (L d) (B d) (h,x.2) - waveFn p A h) x.1 +
    test p w (waveFn p A) x.1 = _
  rw [test_sub p w (fun h => Shore.cut (F d) (L d) (B d) (h,x.2)) (waveFn p A),sub_add_cancel]
  exact clean p w (L d x.2) (B d x.2) (F d x.2) hx.1

include ht hp hk hr hs hm in
theorem reverse (t : along p m (direct θ p k r s) L B A) (w : ℝ) :
    let M := Shore.inspect p w (direct θ p k r s 0)
    Inner.finishes M ∧ Tendsto M joint (𝓝 (Wedge.group p A w)) ∧
      Tendsto (fun h => limUnder future (fun b => M (h,b))) pos0 (𝓝 (Wedge.group p A w)) := by
  have j := fixed_tones ht p hk hr hp hs w
  have q := recover_tone ht p hk hr hp hs hm w (Wedge.group p A w)
    (fun c hc => along.test_limit p t w hc)
  refine ⟨j,q,Wedge.iterated q ?_⟩
  filter_upwards [j] with h v using v.out

end MWZ.Rim
