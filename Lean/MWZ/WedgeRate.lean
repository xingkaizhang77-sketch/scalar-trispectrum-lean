module
public import MWZ.WedgeVanish
/-! A positive scale bound shared by all tones, selected from the remainder alone. No value of the target waveform enters this bound. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

abbrev Path := ℝ → ℝ → ℝ → ℝ
def Positive (ρ : Path) := ∀ a e x : ℝ, a<0 → 0<e → e≤1 → 0<x → 0<ρ a e x ∧ ρ a e x ≤ x
def Below (ρ H : Path) := ∀ a e x : ℝ, a<0 → 0<e → e≤1 → 0<x → H a e x ∈ Ioo 0 (ρ a e x)

def Controls (R : ℝ → Cutoffs → ℝ → ℂ) (ρ : Path) :=
  ∀ a e x : ℝ, a<0 → 0<e → e≤1 → 0<x → ∀ h ∈ Ioo 0 (ρ a e x), ∀ i : Join.Labels,
    ‖Join.measured p (freqAt p i) (R e (W a (-x))) h‖ < x

theorem envelope {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {s d D : ℝ} (H : Family Y X s d D)
    (hp : 0<p.l) :
    ∃ ρ, Positive ρ ∧ Controls p (fun e v => remaining v p (sortedMom (X 0))
      (Trace.pos H 0) (Trace.pos H 1) e) ρ := by
  let R := fun e v => remaining v p (sortedMom (X 0)) (Trace.pos H 0) (Trace.pos H 1) e
  have m (a e x : ℝ) : ∃ y : ℝ, (a<0 → 0<e → e≤1 → 0<x →
      (0<y ∧ y≤x) ∧ ∀ h ∈ Ioo 0 y, ∀ i : Join.Labels,
        ‖Join.measured p (freqAt p i) (R e (W a (-x))) h‖ < x) := by
    by_cases c : a<0 ∧ 0<e ∧ e≤1 ∧ 0<x
    · have l : ∀ᶠ h in pos0, ∀ i : Join.Labels,
          ‖Join.measured p (freqAt p i) (R e (W a (-x))) h‖ < x := by
        rw [eventually_all]
        intro i
        exact (silent (W a (-x)) p H hp c.2.1 _).norm.eventually
          (Iio_mem_nhds (by rw [norm_zero]; exact c.2.2.2))
      obtain ⟨y,hy,k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp l
      exact ⟨min x y,fun _ _ _ hx => ⟨⟨lt_min hx hy,min_le_left _ _⟩,
        fun _ hu => k ⟨hu.1,hu.2.trans_le (min_le_right _ _)⟩⟩⟩
    · exact ⟨0,fun u v w z => (c ⟨u,v,w,z⟩).elim⟩
  choose ρ hρ using m
  exact ⟨ρ,fun a b c d e f g => (hρ a b c d e f g).1,fun a b c d e f g => (hρ a b c d e f g).2⟩

variable {ρ H : Path} (r : Positive ρ) (v : Below ρ H) {a : ℝ} (ha : a<0)
    (he : 0<e) (he' : e≤1)

lemma exists_path (r : Positive ρ) : ∃ H, Below ρ H :=
  ⟨fun a e x => ρ a e x / 2,fun a b c d e f g =>
    ⟨half_pos (r a b c d e f g).1,half_lt_self (r a b c d e f g).1⟩⟩

include r v ha he he' in
lemma tends : Tendsto (fun x => (H a e x,-x)) pos0 joint := by
  have f : Tendsto (H a e) pos0 pos0 := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_id.mono_left nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with x hx using (v a e x ha he he' hx).1.le
      · filter_upwards [self_mem_nhdsWithin] with x hx using
          (v a e x ha he he' hx).2.le.trans (r a e x ha he he' hx).2
    · filter_upwards [self_mem_nhdsWithin] with x hx using (v a e x ha he he' hx).1
  have g : Tendsto (fun x : ℝ => -x) pos0 future := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).neg
    · filter_upwards [self_mem_nhdsWithin] with x hx using neg_lt_zero.mpr hx
  exact f.prodMk g

end MWZ.Wedge
