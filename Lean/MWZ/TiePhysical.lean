module
public import MWZ.TieExpansion
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The samples use the complete sector propagators before the soft limit. At fixed positive damping the past limit agrees with the real-axis cutoff integral. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable (W : Cutoffs) (p : Model) (hp : 0<p.l) {k r h δ : ℝ}
  (hk : 0<k) (hr : 0<r) (hd : 0<δ)

def samples (k r h δ : ℝ) (t : ℝ × ℝ) :=
  if hh : 0<h then Sector.six (Span.phys W hh) p k (r/h) (t.1^((1:ℝ)/24)) (δ/h) t.2 t.1 false
  else 0

def rawSignal (k r δ h : ℝ) := limUnder (pos0.curry pos0) (samples W p k r h δ)

include hd in
theorem real_cutoff (k r : ℝ) (hh : 0<h) :
    ∀ᶠ t in pos0.curry pos0, Tendsto
      (fun x => Sample.channelPart (Sector.clip (Span.phys W hh) x) p (t.1^((1:ℝ)/24)) (δ/h)
        (Geometry.quad k (r/h)) t.1 false) atBot (𝓝 (samples W p k r h δ t)) := by
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin] with s hs
  have g := mem_Ioi.mp hs
  have a := Sector.six_samples (Span.phys W hh) p k (r/h) g
    (Real.rpow_pos_of_pos g ((1:ℝ)/24)) (div_pos hd hh).le
  filter_upwards [a.filter_mono (show pos0 ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)] with θ hθ
  rw [samples,dite_eq_left hh]
  exact hθ false

lemma quad (hk : 0<k) (hr : 0<r) :
    let K := Geometry.quad k r 0
    0<mag (K 1) ∧ mag (K 0)=mag (K 1) ∧ K 0+K 1=0 ∧ 0<mag (K 2) ∧ 0<mag (K 3) ∧
      mag (K 2)=mag (K 3) ∧ K 2+K 3=0 ∧ mag (K 1)=k ∧ mag (K 3)=r := by
  obtain ⟨a,b,c,d⟩ := Geometry.lengths hk hr (left_mem_Icc.mpr (lt_min hk hr).le)
  refine ⟨b.symm ▸ hk,a.trans b.symm,?_,c.symm ▸ hr,d.symm ▸ hr,c.trans d.symm,?_,b,d⟩
  · apply (Geometry.duo k r 0).1.trans
    ext i
    fin_cases i <;> rfl
  · apply (Geometry.duo k r 0).2.trans
    ext i
    fin_cases i <;> simp

include hp hk hr hd in
lemma soft :
    let K := Geometry.quad k r 0
    ∀ᶠ h in pos0, Tendsto (samples W p k r h δ) (pos0.curry pos0)
      (𝓝 (OpenEnd.result p (Span.change K h) (quad hk hr).1 (quad hk hr).2.1 (h*W.b) (δ/h))) := by
  intro K
  have m : ∀ᶠ h in pos0, -1<h*W.b := (Mean.towards W.hb).eventually
    (show ∀ᶠ b in future, -1<b from mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (-1:ℝ)<0)))
  filter_upwards [m,Ioo_mem_nhdsGT (div_pos hr hk)] with h hb hh
  have g : k<r/h := (lt_div_iff₀ hh.1).mpr ((mul_comm k h).trans_lt ((lt_div_iff₀ hk).mp hh.2))
  obtain ⟨_,_,d⟩ := Common.physical hk hr hh.1 g.le
  rw [Common.sorted_quad hk (div_pos hr hh.1) g.le] at d
  have t := OpenEnd.read (Span.phys W hh.1) hb.le p hp (div_pos hd hh.1) hk g
  have f : OpenEnd.value p hk g (h*W.b) (δ/h) =
      OpenEnd.result p (Span.change K h) (quad hk hr).1 (quad hk hr).2.1 (h*W.b) (δ/h) := by
    unfold OpenEnd.value
    congr 1
  rw [← f]
  apply t.congr'
  filter_upwards with t
  rw [samples,dite_eq_left hh.1]

include hp hk hr hd in
theorem full :
    let K := Geometry.quad k r 0
    Tendsto (fun h : ℝ =>
      (rawSignal W p k r δ h - (h:ℂ)^3 * Tilt.leading p K W δ) / (h:ℂ)^(9/2:ℂ) -
        Wedge.synthesis p (modes W p K δ) h) pos0 (𝓝 0) := by
  intro K
  have z := quad hk hr
  apply (expansion W p K z.1 z.2.1 z.2.2.2.1 z.2.2.2.2.1 hd z.2.2.1 hp).congr'
  filter_upwards [soft W p hp hk hr hd] with h hh
  have ne : NeBot (pos0.curry pos0) := by
    refine ⟨fun e => ?_⟩
    have u : ∀ᶠ _ in pos0.curry pos0, False := by rw [e]; simp
    rw [eventually_curry_iff] at u
    obtain ⟨_,v⟩ := u.exists
    obtain ⟨_,a⟩ := v.exists
    exact a
  rw [rawSignal,hh.limUnder_eq]


end MWZ.Tie

