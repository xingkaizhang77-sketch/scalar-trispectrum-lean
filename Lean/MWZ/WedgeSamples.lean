module
public import MWZ.WedgeDiagonal
/-! Restore both signed observables from physical samples. The local observable is read along a moving family of windows. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

variable (K : Mom) (hi : 0<mag (K 0)) (hj : 0<mag (K 1)) (hk : 0<mag (K 2))
    (hl : 0<mag (K 3)) (al : mag (K 0) = mag (K 1)) (hz : K 0+K 1=0) (hp : 0<p.l)
    (eq : mag (K 2) = mag (K 3)) (z : K 2+K 3=0)
    {ρ H : Path} (r : Positive ρ) (v : Below ρ H)
    (c : Controls p (fun d w => remaining w p K hi hj d) ρ)
    (F : ℝ → Cutoffs → ℝ → ℂ)
    (hf : ∀ d, 0<d → ∀ᶠ h in pos0, ∀ w, F d w h = Join.integral w p K d h)

include hp hk hl hj al hz
lemma identify (x : ℝ) (he : 0<e) (he' : e≤1) :
    Join.rebuild p (before (factored p K e) w.a) x =
      synthesis p (coeff p K e (frozen p K w.a)) x := by
  refine measured p hk hl he he' w.ha x _ ?_
  intro y hy
  simp only [factor_eq _ _ _ hk hl hy]
  exact first p hk hl he he' w.ha (base_end p K hj w.ha al hz hp) hy

include eq z r v c hf in
theorem average (hα : p.α ≠ 0) (hh : 0<h) (hr : mag (K 1) ≤ mag (K 3)/h) :
    Evaluates (moving p F H h)
      (Local.printedLocal p (mag (K 1)) (mag (K 3)/h) -
        (h:ℂ)^(9/2:ℂ) * released p K h) := by
  obtain ⟨L,M,N⟩ := common p K hj hk hl al hz eq z hp hα hh hr
  refine ⟨L,fun e he => ?_,N⟩
  have he' := lt_min he one_pos
  have h1 := min_le_right e (1:ℝ)
  have same (w : Cutoffs) : recover p F H (min e 1) w.a h =
      Join.rebuild p (before (factored p K (min e 1)) w.a) h :=
    (restore p hi hj hk hl al hz hp w.ha he' h1 r v c F (hf _ he') h).trans
      (identify w p K hj hk hl al hz hp h he' h1).symm
  simpa only [observe,moving,Join.avg,same] using M e he

omit hp hk hl hj al hz in
theorem samples {k r : ℝ} (hk : 0<k) (hr : 0<r) :
    ∀ d, 0<d → ∀ᶠ h in pos0, ∀ w,
      Sample.scan w p k r d h = Join.integral w p (Geometry.quad k r 0) d h := by
  intro d hd
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr hk)] with x hx
  have u : k<r/x := by rw [lt_div_iff₀ hx.1,mul_comm]; exact (lt_div_iff₀ hk).mp hx.2
  intro w
  exact (Sample.physical w p d hd.le hk hr hx.1 u).limUnder_eq

def result (k r : ℝ) (H : Path) (x : ℝ) :=
  moving p (fun d w => Sample.scan w p k r d) H x

def value (k r : ℝ) (H : Path) (x : ℝ) :=
  limUnder pos0 (fun e => limUnder pos0 (result p k r H x e))

def signal (k r : ℝ) (H : Path) (x s : ℝ) :=
  value p k r H x + Replay.nonlocalPart p (Geometry.quad k (r/x)) s

end MWZ.Wedge
