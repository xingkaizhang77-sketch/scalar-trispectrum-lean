module
public import MWZ.SwitchAnswer
/-! The sampled full channel has a genuine limit over the two cutoffs.
The Hankel error has not been discarded in this limit. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switch
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e : ℝ)

open MWZ.Angle MWZ.Moving MWZ.Spectrum MWZ.FiniteCollapsed
variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a : ℝ} (H : Family Y X a d D)
  {ι : Type} {l : Filter ι} {E S : ι → ℝ} (soft : Tendsto S l pos0)
  (release : Tendsto E l pos0)

def rest (X : ℝ → Mom) (s : ℝ) :=
  samples p.m s (fun t => Tilt.released p X t e)

def full (X : ℝ → Mom) (s : ℝ) :=
  (rest p e X s - rest p e X (Moving.shift p.m s))/2 + result p (X 0) s e

include H in
lemma one_end :
    ∀ᶠ s in pos0, ∀ e : ℝ, 0<e → e ≤ 1 →
      Tendsto (fun t => Tilt.error p (X s) s e (windowAt t)) Tilt.ends
        (𝓝 (Tilt.released p X s e)) := by
  filter_upwards [self_mem_nhdsWithin,Tilt.physical H] with s hs h
  intro e he he'
  apply (Tilt.valid p X s hs e he he' h.1 h.2.1 h.2.2 H.lower H.upper).congr'
  filter_upwards [Tilt.allowed_ends] with t ht
  rw [Tilt.sampled,windowAt,dite_eq_left ht,dite_eq_left ht]

include H in
lemma single_read :
    ∀ᶠ s in pos0, ∀ e : ℝ, 0<e → e ≤ 1 →
      Tendsto (fun t => read (windowAt t) p e X s - together (windowAt t) p e (X 0) s)
        Tilt.ends (𝓝 (rest p e X s)) := by
  filter_upwards [self_mem_nhdsWithin,nearby p.m (data H),nearby p.m (one_end p H)] with s hs h o
  intro e he he'
  have M (x : ℝ) (hx : x ∈ locs p.m s) := o x (List.mem_append_left _ hx) e he he'
  have T := (((M (period p.m (period p.m s)) (by simp [locs])).sub
    ((M (period p.m s) (by simp [locs])).const_mul ((gain p.m:ℂ)^2+(gain p.m:ℂ)^4))).add
      ((M s (by simp [locs])).const_mul ((gain p.m:ℂ)^6))).div_const (Probe.den p.m)
  apply T.congr'
  exact .of_forall fun t => by
    dsimp only
    rw [exact_difference _ _ _ (mem_Ioi.mp hs) H.lower H.refband
      (by rw [H.zero.1,H.zero.2,add_zero])
      (fun x hx => (h x (List.mem_append_left _ hx)).2.2.2.2)]
    rfl

include H in
theorem measured :
    ∀ᶠ s in pos0, ∀ e : ℝ, 0<e → e ≤ 1 →
      Tendsto (fun t => channelPart (windowAt t) p e X s true) Tilt.ends
        (𝓝 (full p e X s)) := by
  filter_upwards [self_mem_nhdsWithin,single_read p H,(Probe.scale p.m).eventually
    (single_read p H)] with s hs z v
  intro e he he'
  apply ((((z e he he').sub (v e he he')).div_const 2).add
    (result_window p e H s he he')).congr'
  exact .of_forall fun t => by
    dsimp only
    rw [channelPart,roll _ _ _ (mem_Ioi.mp hs),initial,ite_eq_left rfl]
    ring
end MWZ.Switch
