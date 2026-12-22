module
public import MWZ.SwitchTotal
/-! Read the initial surface only after the pointwise late limit.
No average is applied to the final-time remainder in this definition. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Join
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe

def closing (F : Cutoffs → ℂ) (a t : ℝ) :=
  if h : a < 0 ∧ t < 0 then F (restrictTo a t h.1 h.2) else 0

def past (F : Cutoffs → ℂ) (a : ℝ) := limUnder future (closing F a)

structure First (F : Cutoffs → ℂ) (x : ℂ) : Prop where
  converges : ∀ a, a < 0 → Tendsto (closing F a) future (𝓝 (past F a))
  earlier : Reads (fun w => past F w.a) x

variable {F G : Cutoffs → ℂ} {f g : Wave} {x y : ℂ}

lemma make (h : ∀ a, a < 0 → Tendsto (closing F a) future (𝓝 (f a)))
    (k : Reads (fun w => f w.a) x) : First F x := by
  have e (a : ℝ) (ha : a<0) : past F a = f a := (h a ha).limUnder_eq
  exact ⟨fun a ha => by rw [e a ha]; exact h a ha,
    reads_window k fun w _ => e _ w.ha⟩

lemma First.add (h : First F x) (k : First G y) :
    First (fun w => F w + G w) (x+y) := by
  refine make (f := fun a => past F a + past G a) ?_ (h.earlier.add k.earlier)
  intro a ha
  apply ((h.converges a ha).add (k.converges a ha)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [closing,dite_eq_left (show a<0 ∧ t<0 from ⟨ha,ht⟩)]

lemma First.scale (h : First F x) (c : ℂ) : First (fun w => c*F w) (c*x) := by
  refine make (f := fun a => c*past F a) ?_ (h.earlier.scale c)
  intro a ha
  apply ((h.converges a ha).const_mul c).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [closing,dite_eq_left (show a<0 ∧ t<0 from ⟨ha,ht⟩)]

lemma First.sub (h : First F x) (k : First G y) :
    First (fun w => F w - G w) (x-y) := by
  simpa only [neg_one_mul,← sub_eq_add_neg] using h.add (k.scale (-1))

lemma First.change (h : First F x) (e : ∀ w : Cutoffs, w.a ≤ w.b → G w = F w) : First G x := by
  refine make (f := past F) ?_ h.earlier
  intro a ha
  apply (h.converges a ha).congr'
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht
  simp only [closing,dite_eq_left (show a<0 ∧ t<0 from ⟨ha,ht.2⟩)]
  exact (e _ ht.1.le).symm

lemma only_past (h : Reads (fun w => f w.a) x) : First (fun w => f w.a) x := by
  refine make (f := f) ?_ h
  intro a ha
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [closing,dite_eq_left (show a<0 ∧ t<0 from ⟨ha,ht⟩),restrictTo]

lemma vanish (h : ∀ a, a<0 → Tendsto (closing F a) future (𝓝 0)) : First F 0 :=
  make (f := fun _ => 0) h Reads.zero

lemma additive_end (h : Reads F x)
    (c : ∀ w : Cutoffs, F w = f w.a + g w.b)
    (t : Tendsto g future (𝓝 y)) : First F x := by
  have r := h.add ((Surface.closed g y t).scale (-1))
  have k : Reads (fun w => f w.a) (x-y) := by
    rw [neg_one_mul,← sub_eq_add_neg] at r
    apply reads_window r
    intro w _
    simp only [c,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have u : Reads (fun _ => y) y := (Surface.stable y).read tendsto_const_nhds
  refine make (f := fun a => f a + y) ?_ ?_
  · intro a ha
    apply (t.const_add (f a)).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [closing,dite_eq_left ⟨ha,mem_Iio.mp hz⟩,c]
    rfl
  · have z := k.add u;rw [sub_add_cancel] at z;exact z
end MWZ.Join
