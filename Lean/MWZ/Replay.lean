module
public import MWZ.SampleTotal
/-! Both signed components reconstructed at arbitrary fixed phase.
Use the established orders of limits, then take the large-parameter ray. -/
open Complex Filter Set Clock Clock.Bulk Clock.Paper
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Replay
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe MWZ.Spectrum
open MWZ.Surface (ray)
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)
variable {s k r h : ℝ}

def localPart (k r h : ℝ) :=
  limUnder pos0 (fun e => limUnder pos0 (Sample.result p k r h e))

lemma evaluate {z : ℂ} (u : InIn.Evaluates (Sample.result p k r h) z) :
    localPart p k r h = z := by
  obtain ⟨f,a,b⟩ := u
  apply Tendsto.limUnder_eq
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (a e he).limUnder_eq.symm

def sampleAt (X : ℝ → Mom) (s : ℝ) (z : ℕ × ℝ × ℝ) :=
  let t := Probe.path p.m s z.1
  Sample.channelPart (Switch.windowAt z.2) p (t^((1:ℝ)/24)) 0 X t true

def nonlocalPart (X : ℝ → Mom) (s : ℝ) :=
  limUnder ((atTop : Filter ℕ).curry Tilt.ends) (sampleAt p X s)

include H in
lemma phase (ha : p.α≠0) (hs : 0<s) (j : ℕ) :
    Probe.printed p (Probe.path p.m s j) (X 0) = Probe.printed p s (X 0) := by
  have hm := Action.mu_pos p.principal
  have h : 0<Probe.path p.m s j := by unfold Probe.path Probe.gain; positivity
  have v := Probe.read_pair p H h ha
  have eq : Probe.diagonal p (Probe.path p.m s j) (X 0) = Probe.diagonal p s (X 0) :=
    funext fun l => funext fun r => Probe.cycles p _ hs l r j
  rw [eq] at v
  exact v.unique (Probe.read_pair p H hs ha)

include H in
lemma repeat_phase (ha : p.α≠0) (hs : 0<s) :
    Tendsto (sampleAt p X s) ((atTop : Filter ℕ).curry Tilt.ends)
      (𝓝 (Probe.printed p s (X 0))) := by
  have f : Tendsto (Probe.path p.m s) atTop pos0 := Probe.approach (Action.mu_pos p.principal) hs
  have u := Switch.nonlocal_check p H f (Tilt.diagonal_rate.1.comp f) (Tilt.diagonal_rate.2.comp f) ha
  have a := u.add_const (Probe.printed p s (X 0))
  rw [zero_add] at a
  apply a.congr
  intro z
  simp only [Function.comp_apply,sampleAt,Sample.baseline,phase p H ha hs,sub_add_cancel]

include H in
lemma resolve (ha : p.α≠0) (hs : 0<s) :
    nonlocalPart p X s = Probe.printed p s (X 0) := by
  have ne : NeBot ((atTop : Filter ℕ).curry Tilt.ends) := by
    refine ⟨fun e => ?_⟩
    have u : ∀ᶠ _ in ((atTop : Filter ℕ).curry Tilt.ends), False := by rw [e]; simp
    rw [eventually_curry_iff] at u
    obtain ⟨_,v⟩ := u.exists
    obtain ⟨_,z⟩ := v.exists
    exact z
  exact (repeat_phase p H ha hs).limUnder_eq

def signal (k r h s : ℝ) := localPart p k r h +
  nonlocalPart p (Geometry.quad k (r/h)) s

variable (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
include g pot hg in
theorem combined (hl : 0<p.l) (ha : p.α≠0) (hk : 0<k) (hr : 0<r) (kr : k≤r)
    (hh : 0<h) (le : k≤r/h) (hs : 0<s) :
    signal p k r h s = (TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k (r/h) (r/h) s : ℂ) -
        Trace.harmonics p (Span.change (Geometry.quad k r 0) h) := by
  have a := evaluate p (Sample.wave p g pot hg hl ha hk hr kr hh le)
  obtain ⟨Y,F⟩ := Geometry.realizable hk (div_pos hr hh)
  obtain ⟨_,b,_,c⟩ := Geometry.lengths hk hr (left_mem_Icc.mpr (lt_min hk hr).le)
  have j : mag (Geometry.quad k r 0 1) = k := b
  have l : mag (Geometry.quad k r 0 3) = r := c
  obtain ⟨_,u,_,v⟩ := Geometry.lengths hk (div_pos hr hh) (left_mem_Icc.mpr (lt_min hk (div_pos hr hh)).le)
  let B := Geometry.quad k (r/h) 0
  have i : mag (B 1) = k := u
  have t : mag (B 3) = r/h := v
  have d := Local.sum_paper p (B 1) (B 3) s
  unfold Moving.paper at d
  rw [i,t] at d
  rw [signal,a,resolve p F ha hs,exact_scale p _ (j.symm ▸ hk) (l.symm ▸ hr) hh,d]
  unfold Probe.printed
  change _ + (a24 _ _ _ _ _ (mag (B 1)) (mag (B 3)) _ : ℂ) = _
  rw [i,t]
  abel

include g pot hg in
theorem large (ha : p.α≠0) (hl : p.m<p.l) (hk : 0<k) (hr : 0<r) (kr : k≤r)
    (hh : 0<h) (le : k≤r/h) (hs : 0<s) :
    Tendsto (fun n : ℝ => (n:ℂ) * (signal (ray p n) k r h s -
      TeX.collapsedWave p.α p.Λ p.c (n*p.l) (n*p.m) (k+k) (r/h+r/h) (k*k*(r/h)*(r/h))))
      atTop (𝓝 0) := by
  have a : 0<p.m := Action.mu_pos p.principal
  have b := div_pos hr hh
  let K := Span.change (Geometry.quad k r 0) h
  obtain ⟨_,u,_,v⟩ := Geometry.lengths hk hr (left_mem_Icc.mpr (lt_min hk hr).le)
  have j : 0<mag (K 1) := show 0<mag (Geometry.quad k r 0 1) from
    (show mag (Geometry.quad k r 0 1) = k from u).symm ▸ hk
  have l : 0<mag (K 3) := Mean.pos hh (show 0<mag (Geometry.quad k r 0 3) from
    (show mag (Geometry.quad k r 0 3) = r from v).symm ▸ hr)
  apply (Spectrum.comparison K j l p.α p.c p.scale_pos a hl hk hk b b hs).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  obtain ⟨A,B,C,L,M⟩ := Surface.values p hn
  have f : (ray p n).α ≠ 0 := A.symm ▸ ha
  rw [combined (ray p n) g pot hg (L.symm ▸ mul_pos hn (a.trans hl)) f hk hr kr hh le hs,
    Spectrum.restore _ _ f,A,B,C,L,M]

end MWZ.Replay
