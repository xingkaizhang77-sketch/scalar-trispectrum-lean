module
public import MWZ.CrossMajor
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
open MWZ.Shore (Ready grouped row cell masks growth_mask combined tail)
variable {n d m : ℕ} {c : ℝ} (hm : 8*(d+1)<m) (hc : 0<c) {G : Weight n}
    (hg : ∀ W, Order.acceptable W G) (u : ∀ a, Uniform (G a))
    (j : Fin n) (p : Model) (q : Bool) (F : ℝ → Weight n)
    (hs : ∀ h, 0<h → Scaled p q h (F h) G)

def near (F : ℝ × ℝ → ℂ) := Tendsto F Wedge.joint (𝓝 0)

lemma near.add {F J : ℝ × ℝ → ℂ} (h : near F) (k : near J) : near (fun x => F x + J x) := by
  unfold near at *
  simpa only [add_zero] using h.add k

lemma total {ι : Type} [Fintype ι] {f : ι → ℝ × ℝ → ℂ} (h : ∀ i, near (f i)) :
    near (fun x => ∑ i, f i x) := by
  unfold near at *
  simpa using tendsto_finsetSum Finset.univ (fun i _ => h i)

lemma scale {f : ℝ × ℝ → ℂ} (h : near f) {g : ℝ → ℂ} (M : ℝ) (t : ∀ h, 0<h → ‖g h‖ ≤ M) :
    near (fun x => g x.1 * f x) := by
  unfold near at *
  have r := h.norm.const_mul M
  rw [norm_zero,mul_zero] at r
  apply squeeze_zero_norm' _ r
  filter_upwards [Wedge.start] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (t _ hx.1) (norm_nonneg _)

variable (V : Bool → Bool → ℝ → Wave)
include hs in
lemma change :
    ∀ᶠ x : ℝ × ℝ in Wedge.joint, grouped p q j G (Moment.path m c x.1) V x = cell p j F (Moment.path m c x.1) V x := by
  filter_upwards [Wedge.start] with x hx
  simp only [grouped,Shore.row,Finset.mul_sum,cell,Finset.sum_div]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have g : (x.1:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hx.1.ne'))
  rw [← Finset.mul_sum,masks j p V, Tie.pull p q i j hx.1 hx.2 (hs _ hx.1),Join.normPhase]
  field_simp


include hm hc hg u hs in
lemma cells (hv : ∀ i b, Ready (V i b)) (hd : ∀ i b, Moment.decay (V i b))
    (g : ∀ b, controlled (Even.mask G j b) j d) :
    near (fun x => cell p j F (Moment.path m c x.1) V x) := by
  apply Tendsto.congr' (change j p q F hs V)
  apply total
  intro i
  refine scale ?_ (g:=wave p q i) 1 (fun _ hh => (Spectrum.unit p q i hh).le)
  apply total
  intro b
  have z := (small j (index p.m (!i)) hm hc (fun W => Even.mask_reg W b j (hg W))
    (growth_mask j u b) (hv i b) (hd i b) (g b)).const_mul (Rate.coeff p b i)
  rw [mul_zero] at z
  exact z

end MWZ.Cross
