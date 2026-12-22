module
public import MWZ.CrossRegular
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Cross
open MWZ.Window MWZ.Window.Late
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
open MWZ.Moment (path)
open MWZ.Shore (Shape Piece short)
lemma near.congr {F G : ℝ × ℝ → ℂ} (h : near F) (j : F =ᶠ[Wedge.joint] G) : near G :=
  Tendsto.congr' j h
lemma near.sub {F G : ℝ × ℝ → ℂ} (h : near F) (g : near G) : near (fun x => F x - G x) := by
  unfold near at *
  simpa only [sub_zero] using h.sub g
lemma near.mul {F : ℝ × ℝ → ℂ} (h : near F) (c : ℂ) : near (fun x => c * F x) := by
  unfold near at *
  simpa only [mul_zero] using h.const_mul c
structure Part (F : Shape) (K : Piece) : Prop where
  finite : ∀ᶠ x in Wedge.joint, Integrable (K x) (short x)
  small : near (fun x => F x - ∫ t, K x t ∂short x)

variable {F J : Shape} {K L : Piece}
lemma Part.sub (h : Part F K) (g : Part J L) :
    Part (fun x => F x - J x) (fun x t => K x t - L x t) := by
  constructor
  · filter_upwards [h.finite,g.finite] with x m n
    exact m.sub n
  apply (near.sub h.small g.small).congr
  filter_upwards [h.finite,g.finite] with x m n
  rw [integral_sub m n];ring

lemma Part.add (h : Part F K) (g : Part J L) :
    Part (fun x => F x + J x) (fun x t => K x t + L x t) := by
  constructor
  · filter_upwards [h.finite,g.finite] with x m n
    exact m.add n
  apply (h.small.add g.small).congr
  filter_upwards [h.finite,g.finite] with x m n
  rw [integral_add m n];ring

lemma Part.scale (h : Part F K) (g : ℝ → ℂ) (M : ℝ) (m : ∀ a, 0<a → ‖g a‖ ≤ M) :
    Part (fun x => g x.1 * F x) (fun x t => g x.1 * K x t) := by
  refine ⟨h.finite.mono (fun _ i => i.const_mul _), (Cross.scale h.small (g:=g) M m).congr ?_⟩
  filter_upwards with x
  rw [integral_const_mul,mul_sub]

lemma Part.mul (h : Part F K) (c : ℂ) :
    Part (fun x => c * F x) (fun x t => c * K x t) := h.scale _ ‖c‖ fun _ _ => le_rfl

lemma Part.replace (h : Part F K) (j : F =ᶠ[Wedge.joint] J)
    (e : ∀ᶠ x in Wedge.joint, K x =ᵐ[short x] L x) : Part J L := by
  constructor
  · filter_upwards [h.finite,e] with x i r
    exact i.congr r
  apply h.small.congr
  filter_upwards [j,e] with x y z
  rw [y,integral_congr_ae z]

lemma Part.shift (h : Part F K) (g : near J) : Part (fun x => F x + J x) K := by
  refine ⟨h.finite,(h.small.add g).congr ?_⟩
  filter_upwards with x
  ring

lemma both {f : Bool → Shape} {k : Bool → Piece} (h : ∀ i, Part (f i) (k i)) :
    Part (fun x => ∑ i, f i x) (fun x t => ∑ i, k i x t) := by
  simp only [Fintype.sum_bool]
  exact (h true).add (h false)


end MWZ.Cross
