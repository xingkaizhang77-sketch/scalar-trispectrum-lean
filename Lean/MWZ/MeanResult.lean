module
public import MWZ.MeanJoint
/-! Compare both pieces in exactly the same prescription. No conclusion
about the hard-ratio spectrum of the remaining ordered integral. -/
open Complex Filter Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Mean
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.Local MWZ.Order MWZ.Probe Shared
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom}
  {a d D : ℝ} (H : Family Y X a d D)

def piece (l r : Cutoffs) :=
  if flipAt (X 0) then Trace.signal p (sortedMom (X 0)) (Trace.pos H 1) r.a l
  else Trace.signal p (sortedMom (X 0)) (Trace.pos H 1) l.a r

def split (s : ℝ) (l r : Cutoffs) :=
  Local.four p s (X 0) l r - piece p H l r

lemma diag (w : Cutoffs) : piece p H w w = Trace.term p H w := by
  simp [piece,Trace.term]

theorem extract (hlam : 0 < p.l) :
    Double (piece p H) (Trace.harmonics p (sortedMom (X 0))) ∧
    Joint (piece p H) (Trace.harmonics p (sortedMom (X 0))) := by
  have i := Trace.pos H 1
  have j := Trace.pos H 3
  have l := Trace.aligned H
  refine ⟨?_,joint p _ i j l.1.2 l.2 hlam _⟩
  have e := both p _ i j l.1.2 l.2 hlam
  unfold piece
  cases flipAt (X 0)
  · exact e
  · exact ⟨e.2,e.1⟩

theorem finite (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (w : Cutoffs) :
    Tendsto (fun s => Link.dyson4 w p p.BG (Y s) - split p H s w w) (𝓝[>] 0)
      (𝓝 (Trace.rest p H w + Link.complementary w p (X 0))) := by
  simp only [split,diag]
  exact Trace.physical p H g pot hg w

def Converges (F : Matrix) (z : ℂ) : Prop :=
  ∀ v, (Twice F v ↔ v=z) ∧ (Twice (fun l r => F r l) v ↔ v=z) ∧
    (Evaluates (simultaneous F) v ↔ v=z)

lemma unique {F : Matrix} {z : ℂ} (h : Double F z) (k : Joint F z) : Converges F z :=
  fun _ => ⟨⟨fun j => j.unique h.1,fun e => e.symm ▸ h.1⟩,
    ⟨fun j => j.unique h.2,fun e => e.symm ▸ h.2⟩,
    ⟨fun j => unique_value j k.limit,fun e => e.symm ▸ k.limit⟩⟩

theorem result (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (hlam : 0 < p.l)
    (ha : p.α ≠ 0) {s : ℝ} (hs : 0 < s) :
    let z : ℂ := TeX.collapsedFinite p.α p.Λ p.c p.l p.m (mag (X 0 1)) (mag (X 0 1))
      (mag (X 0 3)) (mag (X 0 3)) s
    let v := Trace.harmonics p (sortedMom (X 0))
    (∀ w, Tendsto (fun t => Link.dyson4 w p p.BG (Y t) - split p H t w w) (𝓝[>] 0)
      (𝓝 (Trace.rest p H w + Link.complementary w p (X 0)))) ∧
    Converges (Local.four p s (X 0)) z ∧ Converges (piece p H) v ∧
    Converges (split p H s) (z - v) := by
  obtain ⟨e,f⟩ := extract p H hlam
  have i := read_four p H ha hs
  have j := simultaneous_signal p H ha hs
  exact ⟨finite p H g pot hg,unique i j,unique e f,unique (minus i e) (minus_joint j f)⟩
end MWZ.Mean
