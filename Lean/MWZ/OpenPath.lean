module
public import MWZ.OpenGate
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Uniform control for a time-ordered integral as a function of the opposite current time. The final surface may remain fixed or approach zero. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe

variable {ι : Type} {l : Filter ι} {E B : ι → ℝ} {b : ℝ} {o : Bool}

structure Path (l : Filter ι) (E B : ι → ℝ) (b : ℝ) : Prop where
  shrinks : Tendsto E l pos0
  lower : ∀ᶠ x in l, -1 ≤ B x
  surface (t : ℝ) (ht : t<0) : ∀ᶠ x in l, t ≤ B x ↔ t ≤ b

lemma fixed (hb : -1≤b) : Path pos0 id (fun _ => b) b :=
  ⟨tendsto_id,.of_forall fun _ => hb,fun _ _ => .of_forall fun _ => Iff.rfl⟩

lemma joint (h : Tendsto E l pos0) (j : Tendsto B l (𝓝 0)) : Path l E B 0 := by
  refine ⟨h,j.eventually (le_mem_nhds (by norm_num)),?_⟩
  intro t ht
  filter_upwards [j.eventually (le_mem_nhds ht)] with x hx
  simp [hx,ht.le]

lemma Path.strip_eq (h : Path l E B b) (c : ℝ) (o : Bool) {z : ℝ} (hz : 0<z) :
    ∀ᶠ x in l, z ∈ strip (B x) c o ↔ z ∈ strip b c o := by
  filter_upwards [h.surface (-z) (neg_lt_zero.mpr hz)] with _ hx
  cases o <;> simp [strip,Rate.low,hx]

lemma Path.gate_eq (h : Path l E B b) (c : ℝ) (o : Bool) {y : Times 2} (hy : Tilt.neg y) :
    ∀ᶠ x in l, y ∈ gate (B x) c o ↔ y ∈ gate b c o := by
  filter_upwards [h.surface _ (hy 0),h.surface _ (hy 1)] with _ h₀ h₁
  cases o <;> simp [gate,Rate.domain,h₀,h₁]

structure Tame (l : Filter ι) (o : Bool) (F : ι → Wave) (V : Wave) : Prop where
  limit (c : ℝ) : Tendsto (fun x => F x c) l (𝓝 (V c))
  bound {d : ℝ} (hd : 0<d) : ∃ M : ℝ, ∀ᶠ x in l, ∀ c, Rate.weight d c o * ‖F x c‖ ≤ M

variable {F G : ι → Wave} {V U : Wave}
lemma Tame.add (h : Tame l o F V) (g : Tame l o G U) :
    Tame l o (fun x c => F x c + G x c) (fun c => V c + U c) := by
  refine ⟨fun c => (h.limit c).add (g.limit c),?_⟩
  intro d hd
  obtain ⟨A,a⟩ := h.bound hd
  obtain ⟨D,j⟩ := g.bound hd
  refine ⟨A+D,?_⟩
  filter_upwards [a,j] with x m n
  intro c
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Rate.weights hd c o).1.le).trans
  rw [mul_add]
  exact add_le_add (m c) (n c)

lemma Tame.change (h : Tame l o F V) (e : ∀ᶠ x in l, ∀ c, F x c = G x c) :
    Tame l o G V := by
  refine ⟨fun c => (h.limit c).congr' (e.mono fun _ i => i c),?_⟩
  intro d hd
  obtain ⟨A,a⟩ := h.bound hd
  exact ⟨A,(e.and a).mono fun x j c => by rw [← j.1 c];exact j.2 c⟩
end MWZ.OpenEnd
