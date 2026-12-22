module
public import MWZ.BDOrderAEnds

/-! Apply the same finite part to the very same hard densities. In the first
version the full contour is already undamped. In the second the auxiliary
switch is retained until after the closing operation. The real reference
is a subtraction only; the full contribution in both versions is obtained
by integrating the complex SK path. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA
open MWZ.Window MWZ.Spectrum MWZ.General.Protocol
open MWZ.ExchangeDiff (surface closing)
open MWZ.Sector (clip)
set_option maxHeartbeats 1000000

def corrections (w : Cutoffs) (p : Model) (K : Mom) (s e x : ℝ) :=
  General.reference w p K s 0 - General.reference w p K s e - General.rest w p K +
    (two (switched e x) p K s - two (windowed w) p K s)

def held (p : Model) (K : Mom) (θ s e x y : ℝ) :=
  contour (surface x) p K θ s e y + corrections (clip (surface x) y) p K s e x

def bare (p : Model) (K : Mom) (θ s e x y : ℝ) :=
  contour (surface x) p K θ s 0 y - anchor (surface x) p K s +
    two (switched e x) p K s

def pastValue (F : ℝ → ℝ → ℝ → ℂ) (e x : ℝ) := limUnder atBot (F e x)
def read (F : ℝ → ℝ → ℝ → ℂ) :=
  limUnder pos0 (fun e => limUnder pos0 (pastValue F e))

def signal (p : Model) (K : Mom) (θ s : ℝ) := read (bare p K θ s)

/-- The counterterm in each real-axis implementation agrees already on
a finite window. In particular the retarded wedge and closing surface
enter with their distinct signs and remain explicit. -/
theorem exact_rest {p : Model} {K : Mom} {s : ℝ}
    (r : General.Recovery p K s) (t : Same p K s) (w : Cutoffs) :
    General.reference w p K s 0 = two (windowed w) p K s + General.rest w p K ∧
    ∀ e x, corrections w p K s e x =
      two (switched e x) p K s - General.reference w p K s e := by
  have h := t.initial w
  rw [r.full] at h
  have j : General.reference w p K s 0 = two (windowed w) p K s + General.rest w p K :=
    add_left_cancel (h.trans (add_assoc _ _ _))
  refine ⟨j, fun e x => ?_⟩
  rw [corrections,j]
  abel

variable {d D θ s e x : ℝ} {K : Mom} {p : Model} (hθ : Pure.Allowed θ θ)
  (hd : 0<d) (hD : 0<D) (cfg : GeneralDiff.Config d D K)
  (hs : 0<s) (sm : s≤d/4)
  (eq : mag (K 0 + K 1) = s) (f : General.Fixed p K s)
  (r : General.Recovery p K s) (t : Same p K s)

include hθ hd cfg hs sm
include eq f in
theorem before_reduction (w : Cutoffs) (he : 0<e) :
    Tendsto (fun y => contour w p K θ s e y - General.original (clip w y) p K e)
      atBot (𝓝 0) := by
  simpa only [sub_self] using
    (past w hθ hd cfg hs sm p he.le).sub (axis_past w hθ hd cfg hs sm eq f he)

include eq f r t in
theorem after_reduction (he : 0<e) (x : ℝ) :
    Tendsto (fun y => held p K θ s e x y - fromTree (clip (surface x) y) p K s e x)
      atBot (𝓝 0) := by
  apply (before_reduction hθ hd cfg hs sm eq f (surface x) he).congr
  intro y
  rw [held,fromTree,(exact_rest r t _).2]
  abel

include eq f r t in
theorem held_limit :
    (∃ L : Wave, (∀ᶠ e in pos0,
       (∀ x, 0<x → Tendsto (held p K θ s e x) atBot (𝓝 (General.stage p K s e x))) ∧
       Tendsto (pastValue (held p K θ s) e) pos0 (𝓝 (L e))) ∧
      Tendsto L pos0 (𝓝 (General.read p K s))) ∧
    read (held p K θ s) = General.read p K s := by
  obtain ⟨L,g,h⟩ := t.result
  have u : ∀ᶠ e in pos0,
       (∀ x, 0<x → Tendsto (held p K θ s e x) atBot (𝓝 (General.stage p K s e x))) ∧
       Tendsto (pastValue (held p K θ s) e) pos0 (𝓝 (L e)) := by
    filter_upwards [g,self_mem_nhdsWithin] with e v he
    have j (x : ℝ) (hx : 0<x) :
        Tendsto (held p K θ s e x) atBot (𝓝 (General.stage p K s e x)) := by
      simpa only [zero_add,sub_add_cancel] using
        (after_reduction hθ hd cfg hs sm eq f r t (mem_Ioi.mp he) x).add (v.1 x hx)
    refine ⟨j,v.2.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using (j x hx).limUnder_eq.symm
  exact ⟨⟨L,u,h⟩,(h.congr' (u.mono (fun _ j => j.2.limUnder_eq.symm))).limUnder_eq⟩

theorem bare_past (p : Model) (e x : ℝ) :
    Tendsto (bare p K θ s e x) atBot (𝓝 (residual p K θ s x + General.atEnds p K s e x)) :=
  ((past (surface x) hθ hd cfg hs sm p le_rfl).sub_const _).add_const _

include hD f in
theorem bare_limit (small : s≤1)
    (late : Tendsto (GeneralDiff.late p K s) pos0 (𝓝 (GeneralDiff.value p K s))) :
    Evaluates (pastValue (bare p K θ s)) (General.read p K s) ∧
    signal p K θ s = General.read p K s := by
  obtain ⟨L,u,g⟩ := f.restored
  have j (e : ℝ) (he : 0<e) :
      Tendsto (pastValue (bare p K θ s) e) pos0 (𝓝 (GeneralDiff.value p K s + L e)) := by
    apply ((close hd hD cfg hs sm small late hθ).add (u e he)).congr
    intro x
    exact (bare_past hθ hd cfg hs sm p e x).limUnder_eq.symm
  have b := g.const_add (GeneralDiff.value p K s)
  refine ⟨⟨_,j,b⟩,?_⟩
  unfold signal read
  apply Tendsto.limUnder_eq
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with e he using (j e he).limUnder_eq.symm
end MWZ.BDOrderA
