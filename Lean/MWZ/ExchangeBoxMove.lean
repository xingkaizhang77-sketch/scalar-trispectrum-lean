module
public import MWZ.ExchangeBoxGeometry

/-! Pointwise continuity in *all* the external hard vectors, including the
two possible diagonals in class (c). The hard times are still arbitrary. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeBox
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.Attach (Shape HB HE HC leftC rightC)
variable {p : Model} {K : Mom} {i j k : ℝ} {X : ℝ → Mom}

lemma charged_move (p : Model) (z : Option Bool) (a : Bool) (t : ℝ) :
    Continuous (fun Y : Mom => ins p (.charged true z (Y 0) (Y 1)) a t) := by
  cases z with
  | none => simp [ins,Window.factor]; fun_prop
  | some s => cases s <;> simp [ins,Window.factor,fac,scalar,Fin.sum_univ_succ] <;> fun_prop

lemma neutral_move (p : Model) (s a : Bool) (t : ℝ) :
    Continuous (fun Y : Mom => ins p (.neutral s (Y 0) (Y 1)) a t) := by
  cases s <;> simp [ins,Window.factor,fac,scalar,Fin.sum_univ_succ] <;> fun_prop

variable (p : Model) (sh : Shape K i j k) (h : Tendsto X pos0 (𝓝 K))
include sh h

lemma moveB (z : Option Bool) (a : Signs 2) (t : Times 2) (ht : Tilt.neg t) :
    Tendsto (fun q => HB p (X q) true z a t) pos0 (𝓝 (HB p K true z a t)) := by
  have m := tendsto_pi_nhds.mp h
  have A := (charged_move p z (a 0) (t 0)).continuousAt.tendsto.comp h
  have B := (leg_move (hard0 sh) (timeFlag z) (a 0) (t 0)).tendsto.comp (m 0)
  have C := (leg_move (hard1 sh) (timeFlag z) (a 0) (t 0)).tendsto.comp (m 1)
  have D := (leg_move (hard2 sh) true (a 1) (t 1)).tendsto.comp (m 2)
  have E := (prop_move p (pair sh) a t ht 0 1).tendsto.comp ((m 0).add (m 1))
  exact (((((A.const_mul (2:ℂ)).mul B).mul C).mul_const
    (ins p .current (a 1) (t 1))).mul D).mul E

lemma moveE (s d : Bool) (a : Signs 2) (t : Times 2) (ht : Tilt.neg t) :
    Tendsto (fun q => HE p (X q) true s d a t) pos0 (𝓝 (HE p K true s d a t)) := by
  have m := tendsto_pi_nhds.mp h
  have A := (neutral_move p s (a 0) (t 0)).continuousAt.tendsto.comp h
  have B := (leg_move (hard0 sh) (!s) (a 0) (t 0)).tendsto.comp (m 0)
  have C := (leg_move (hard1 sh) (!s) (a 0) (t 0)).tendsto.comp (m 1)
  have D := (leg_move (hard2 sh) d (a 1) (t 1)).tendsto.comp (m 2)
  have E := (prop_move p (hard2 sh) a t ht 0 1).tendsto.comp (m 2)
  exact (((((A.const_mul (2:ℂ)).mul_const
    (ins p (.mixing true d) (a 1) (t 1))).mul B).mul C).mul D).mul E

lemma moveC (d : Bool) (a : Signs 3) (t : Times 3) :
    Tendsto (fun q => HC p (X q) true d a t) pos0 (𝓝 (HC p K true d a t)) := by
  have m := tendsto_pi_nhds.mp h
  have B := (leg_move (hard0 sh) true (a 0) (t 0)).tendsto.comp (m 0)
  have C := (leg_move (hard1 sh) d (a 2) (t 2)).tendsto.comp (m 1)
  have D := (leg_move (hard2 sh) true (a 1) (t 1)).tendsto.comp (m 2)
  exact ((B.const_mul (ins p .current (a 0) (t 0) * ins p .current (a 1) (t 1) *
    ins p (.mixing true d) (a 2) (t 2))).mul C).mul D

lemma moveL (d : Bool) (a : Signs 3) (t : Times 3) (ht : Tilt.neg t) :
    Tendsto (fun q => leftC p (X q) true d a t) pos0 (𝓝 (leftC p K true d a t)) :=
  have m := tendsto_pi_nhds.mp h
  ((moveC p sh h d a t).mul ((prop_move p (pair sh) a t ht 0 1).tendsto.comp
    ((m 0).add (m 1)))).mul ((prop_move p (hard1 sh) a t ht 0 2).tendsto.comp (m 1))

lemma moveR (d : Bool) (a : Signs 3) (t : Times 3) (ht : Tilt.neg t) :
    Tendsto (fun q => rightC p (Attach.route (X q) q) true d a t) pos0
      (𝓝 (rightC p (Attach.route K 0) true d a t)) := by
  have m := tendsto_pi_nhds.mp h
  have w : Tendsto (fun q => X q 0 + ray q) pos0 (𝓝 (K 0 + ray 0)) := by
    rw [show ray 0=0 by funext i;fin_cases i <;> rfl]
    exact (m 0).add ray_limit
  have a0 : 0<mag (K 0+ray 0) := by
    rw [show ray 0=0 by funext i;fin_cases i <;> rfl,add_zero]
    exact hard0 sh
  exact ((moveC p sh h d a t).mul ((prop_move p a0 a t ht 0 1).tendsto.comp w)).mul
    ((prop_move p (hard1 sh) a t ht 1 2).tendsto.comp (m 1))

end MWZ.ExchangeBox
