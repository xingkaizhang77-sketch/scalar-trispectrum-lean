module
public import MWZ.ExchangeOrder
public import MWZ.ExchangeOrderSum
public import MWZ.CentralComponents

/-! A real-axis evaluation of the subtracted tree. At fixed momentum both
integrands have the same damping on every vertex. The second integral
uses the explicit two-branch kernel on the limiting hard configuration.
No contour tilt, fitted coefficient or paper waveform occurs in these
three successive real limits. -/
open Complex Filter Set Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeDiff
open MWZ.Window MWZ.Sector MWZ.Spectrum MWZ.Probe MWZ.Moving MWZ.FiniteCollapsed
open MWZ.Window.Split MWZ.Window.Late
variable (p : Model) (k r : ℝ)

def subtracted (s x e y : ℝ) : ℂ :=
  let w := clip (surface x) y
  Sample.read w p e 0 (Geometry.quad k r) s -
    Sample.channel p (Geometry.quad k r 0) (approxMode s p.m) e 0 collapsed w

def pastValue (s x e : ℝ) := limUnder atBot (subtracted p k r s x e)
def switchValue (s x : ℝ) := limUnder pos0 (pastValue p k r s x)
def endValue (s : ℝ) := limUnder pos0 (switchValue p k r s)

def Successive : Prop :=
  (∀ᶠ s in pos0,
    (∀ᶠ x in pos0,
      (∀ᶠ e in pos0, Tendsto (subtracted p k r s x e) atBot (𝓝 (pastValue p k r s x e))) ∧
      Tendsto (pastValue p k r s x) pos0 (𝓝 (switchValue p k r s x))) ∧
    Tendsto (switchValue p k r s) pos0 (𝓝 (endValue p k r s)) ∧
    endValue p k r s = afterEnds p k r true s + afterEnds p k r false s) ∧
  Tendsto (endValue p k r) pos0 (𝓝 0)

variable {k r} (hk : 0<k) (hr : 0<r)
include hk hr
lemma parts (s x e y : ℝ) (hs : 0<s) :
    let w := clip (surface x) y
    subtracted p k r s x e y =
      (Sample.channelPart w p e 0 (Geometry.quad k r) s true - leading w p k r e 0 s true) +
      (Sample.channelPart w p e 0 (Geometry.quad k r) s false - leading w p k r e 0 s false) := by
  intro w
  dsimp only [subtracted]
  rw [← leading_channel _ p hk hr hs]
  simp only [w,Sample.channelPart,Bool.false_eq_true,ite_true,ite_false]
  ring

theorem successive : Successive p k r := by
  have f := order p hk hr 1 (Pure.allowed zero_lt_one le_rfl)
  have h : ∀ᶠ s in pos0,
      (∀ᶠ x in pos0,
        (∀ᶠ e in pos0, Tendsto (subtracted p k r s x e) atBot (𝓝 (pastValue p k r s x e))) ∧
        Tendsto (pastValue p k r s x) pos0 (𝓝 (switchValue p k r s x))) ∧
      Tendsto (switchValue p k r s) pos0 (𝓝 (endValue p k r s)) ∧
      endValue p k r s = afterEnds p k r true s + afterEnds p k r false s := by
    filter_upwards [(f true).1,(f false).1,self_mem_nhdsWithin] with s a b hs
    have g (x : ℝ) : ∀ᶠ e in pos0, Tendsto (subtracted p k r s x e) atBot
        (𝓝 (switchedError (surface x) p k r true s e +
          switchedError (surface x) p k r false s e)) := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
      obtain ⟨u,v⟩ := a.1 (surface x) e he.1 he.2.le
      obtain ⟨i,j⟩ := b.1 (surface x) e he.1 he.2.le
      exact ((u.sub v).add (i.sub j)).congr fun y => (parts p hk hr s x e y hs).symm
    have z : ∀ᶠ x in pos0, Tendsto (pastValue p k r s x) pos0
        (𝓝 (afterPast p k r true s x + afterPast p k r false s x)) := by
      filter_upwards [a.2.2.1,b.2.2.1] with x u v
      exact (u.add v).congr' ((g x).mono fun _ h => h.limUnder_eq.symm)
    have r₁ := (a.2.2.2.add b.2.2.2).congr' (show
        (fun x => afterPast p k r true s x + afterPast p k r false s x) =ᶠ[pos0]
        switchValue p k r s from z.mono fun _ v => v.limUnder_eq.symm)
    have r₂ : endValue p k r s = _ := r₁.limUnder_eq
    refine ⟨?_,r₂.symm ▸ r₁,r₂⟩
    filter_upwards [z] with x c
    refine ⟨?_,?_⟩
    · filter_upwards [g x] with e h
      unfold pastValue
      rw [h.limUnder_eq]
      exact h
    · unfold switchValue
      rw [c.limUnder_eq]
      exact c
  refine ⟨h,?_⟩
  have v := (f true).2.add (f false).2
  rw [add_zero] at v
  exact v.congr' (h.mono fun _ j => j.2.2.symm)
end MWZ.ExchangeDiff
