module
public import MWZ.ShoreClose
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Dilation and sign separation at the later vertex. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
variable {n : ℕ} {δ : ℝ} (hd : 0<δ) {G : Weight n}
    (hg : ∀ W, Order.acceptable W G) (u : ∀ a, Uniform (G a))
    (j : Fin n) (p : Model) (q : Bool) (F : ℝ → Weight n)
    (hs : ∀ h, 0<h → Scaled p q h (F h) G)

def cell (p : Model) (j : Fin n) (F : ℝ → Weight n) (δ : ℝ)
    (V : Bool → Bool → ℝ → Wave) (x : ℝ × ℝ) :=
   (∑ a : Signs n, ∑ i : Bool, Rate.coeff p (a j) i *
     final (x.1*x.2) (δ/x.1) (F x.1) j (index p.m (!i)) a (V i (a j) (x.1*x.2))) /
     (x.1:ℂ)^(9/2:ℂ)

def grouped (p : Model) (q : Bool) (j : Fin n) (G : Weight n) (δ : ℝ)
    (V : Bool → Bool → ℝ → Wave) (x : ℝ × ℝ) :=
   ∑ i : Bool, wave p q i x.1 * ∑ b, Rate.coeff p b i *
     row δ (Even.mask G j b) j (index p.m (!i)) (V i b) x

variable (V : Bool → Bool → ℝ → Wave)

lemma masks (a : Signs n) (i : Bool) (x : ℝ × ℝ) :
    (∑ b, Rate.coeff p b i *
      final x.2 δ (Even.mask G j b) j (index p.m (!i)) a (fun t => V i b (x.1*x.2) (x.1*t))) =
    Rate.coeff p (a j) i *
      final x.2 δ G j (index p.m (!i)) a (fun t => V i (a j) (x.1*x.2) (x.1*t)) := by
  rw [Finset.sum_eq_single (a j)]
  · simp [Even.mask,final,Tilt.tilt]
  · intro b _ c
    simp [Even.mask,Ne.symm c,final,Tilt.tilt]
  simp

include hs in
lemma change :
    grouped p q j G δ V =ᶠ[Wedge.joint] cell p j F δ V := by
  filter_upwards [Wedge.start] with x hx
  simp only [grouped,row,Finset.mul_sum,cell,Finset.sum_div]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have g : (x.1:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hx.1.ne'))
  rw [← Finset.mul_sum,masks j p V, Tie.pull p q i j hx.1 hx.2 (hs _ hx.1),Join.normPhase]
  field_simp

lemma growth_mask (g : ∀ a, Uniform (G a)) (b : Bool) (a : Signs n) :
    Uniform (Even.mask G j b a) := by
  unfold Even.mask
  by_cases t : a j = b
  · simp only [t,ite_true]
    exact g a
  simp only [ite_eq_right t]
  exact Uniform.const 0

def regular (G : Weight n) (j : Fin n) (δ : ℝ) :=
  ∀ b, Integrable (Tilt.signed (δ/2) 0 (Even.mask G j b) j) (Window.base Tilt.allTime n)

include hd hg u hs in
lemma cells (hv : ∀ i b, Ready (V i b)) (g : regular G j δ) :
    Good (cell p j F δ V) := by
  apply Good.congr _ (change j p q F hs V)
  apply sum
  intro i
  exact (sum (fun b =>
    (close hd (fun W => Even.mask_reg W b j (hg W)) (growth_mask j u b)
      j (index p.m (!i)) (hv i b) (g b)).mul (Rate.coeff p b i))).scale (wave p q i) 1
      (fun _ hh => (Spectrum.unit p q i hh).le)
end MWZ.Shore
