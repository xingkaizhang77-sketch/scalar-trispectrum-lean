module
public import MWZ.RayPaper
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Angle independence before projecting a signal, even with both switches set to zero. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

open MWZ.Spectrum MWZ.Probe MWZ.Moving
variable (w : Cutoffs) (p : Model) {K : Mom} {s e δ θ φ : ℝ} (hs : 0<s) (hk : Fits K s)
    (he : 0≤e) (hd : 0≤δ) (h : Allowed θ θ) (g : Allowed φ φ)
include hs hk he hd h g
lemma down (u : φ≤θ) :
    Sector.sum w θ p K s e δ collapsed = Sector.sum w φ p K s e δ collapsed := by
  have a := (Action.mu_pos p.principal).ne'
  have l : Tendsto (fun n : ℕ => (5/6:ℝ)^n * θ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 5/6) (by norm_num)).mul_const θ
  obtain ⟨n,j⟩ := (l.eventually (gt_mem_nhds g.pos)).exists
  change (5/6:ℝ)^n*θ < φ at j
  clear l
  induction n generalizing θ with
  | zero => simp only [pow_zero,one_mul] at j; exact False.elim (not_lt.mpr u j)
  | succ n ih =>
    rcases le_total (5/6*θ) φ with l|l
    · exact slide w p a hs hk ⟨h.pos,h.small,h.sector,l,u⟩ he hd
    have d : Allowed θ (5/6*θ) := ⟨h.pos,h.small,h.sector,le_rfl,by linarith [h.pos]⟩
    rw [pow_succ,mul_assoc] at j
    exact (slide w p a hs hk d he hd).trans (ih d.next l j)

theorem independence :
    Sector.sum w θ p K s e δ collapsed = Sector.sum w φ p K s e δ collapsed := by
  rcases le_total φ θ with l|l
  · exact down w p hs hk he hd h g l
  exact (down w p hs hk he hd g h l).symm
end MWZ.Pure
