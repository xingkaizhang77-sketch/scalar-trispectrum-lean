module
public import MWZ.EndJoin
/-! One hard end, for one choice of the current branch and of the soft
power. The input consists of integrals and boundary data only. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Branch
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l)
    (hz : k+l=0) (q a : Bool) (v : ℝ)

def surface (k l : Vec) (q a : Bool) (v : ℝ) : Test :=
  fun w => Local.edge p k l q w a v - subterm p l q a v w

def sum4 (k l : Vec) (q a : Bool) (v : ℝ) : ℝ → ℂ :=
  mixedValue p k l q true a v + mixedValue p k l q false a v +
    (mixedValue p l k q true a v + mixedValue p l k q false a v)

def half (k l : Vec) (q : Bool) (A t : ℝ) : Block :=
  fun a v => directValue p l q a v t + sum4 p k l q a v t + mean A (close (surface p k l q a v)) t

def integral4 (k l : Vec) (q a : Bool) (v : ℝ) : Test :=
  fun w => pairMoment w p k l q true a v + pairMoment w p k l q false a v +
    (pairMoment w p l k q true a v + pairMoment w p l k q false a v)

theorem input (k l : Vec) :
    surface p k l q a v + three p k l q a v + integral4 p k l q a v =
    fun w => Local.fp p k l q w a v := by
  funext w
  simp only [surface,three,integral4,Local.fp,rawAt,Pi.add_apply]
  abel

include hl eq in
theorem mix4 : Transfer (integral4 p k l q a v) (sum4 p k l q a v) :=
  ((mixed p hl eq q true a v).add (mixed p hl eq q false a v)).add
    ((mixed p (eq.symm ▸ hl) eq.symm q true a v).add (mixed p (eq.symm ▸ hl) eq.symm q false a v))

include hl eq hz in
theorem boundary (u : Bool) (t : ℝ) (ht : 0<t) :
    let E := surface p k l q a (index p.m u)
    Tendsto (observation E t⁻¹) pos0 (𝓝 (close E t)) := by
  let v := index p.m u
  have r : Reads (surface p k l q a v + three p k l q a v + integral4 p k l q a v)
      (out p l q a v) := by
    rw [input]
    exact Local.read_fp p k l q hl eq hz a u
  obtain ⟨s,J,G,g,_⟩ := mix4 p hl eq q a v
  have d := direct_sample p hl eq hz q a v
  have k := isolate (reg_sub r.1 s) d.1 (initial d) ht (close_sub r s g ht)
  dsimp only
  rw [close,ite_eq_left ht,k.limUnder_eq]
  exact k

include hl eq hz in
theorem recover (u : Bool) : ∀ᶠ A in atTop,
    Tendsto (fun t => half p k l q A t a (index p.m u)) atTop
      (𝓝 (out p l q a (index p.m u))) := by
  let v := index p.m u
  have r : Reads (surface p k l q a v + three p k l q a v + integral4 p k l q a v)
      (out p l q a v) := by
    rw [input]
    exact Local.read_fp p k l q hl eq hz a u
  exact join r (direct_sample p hl eq hz q a v) (direct_value p q a v l) (mix4 p hl eq q a v)
end MWZ.Branch
