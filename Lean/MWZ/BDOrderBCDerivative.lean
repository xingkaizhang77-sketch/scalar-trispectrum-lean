module
public import MWZ.BDOrderBCParts
/-! Derivatives of the actual continuations used at a mixed endpoint.
The derivative estimate comes from the driven mode equation. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.External SoftRetarded
variable {W Y : Wave} {p : Model} {P : Bool → Wave} {S : Bool → Hol} {k : ℝ} {i : Vec}

structure Jet (a : Bool) (r : ℝ) (W : Wave) : Prop where
  lift : Lift a r W (extend W)
  slope : Grade a (deriv (extend W)) r

lemma Jet.of_lift (h : Lift a r W F) (u : Grade a (deriv F) r) : Jet a r W :=
  ⟨by rwa [h.extend_eq],by rwa [h.extend_eq]⟩

lemma Jet.congr (h : Jet a r W) (v : ∀ t<0, W t=Y t) : Jet a r Y := by
  exact Jet.of_lift ⟨h.lift.grade,fun t ht => (h.lift.real t ht).trans (v t ht)⟩ h.slope

lemma Jet.scale (h : Jet a r W) (C : ℂ) : Jet a r (fun t => C * W t) := by
  apply Jet.of_lift (h.lift.scale C)
  exact (h.slope.scale C).congr fun z =>
    ((h.lift.grade.diff z).hasDerivAt.const_mul C).deriv.symm

lemma Jet.sub (h : Jet a r W) (j : Jet a r Y) : Jet a r (fun t => W t-Y t) := by
  have b : Lift a r (fun t => W t-Y t) (fun z => extend W z-extend Y z) := by
    exact ⟨h.lift.grade.sub j.lift.grade,fun x hx => by rw [h.lift.real x hx,j.lift.real x hx]⟩
  apply Jet.of_lift b
  exact (h.slope.sub j.slope).congr fun z =>
    ((h.lift.grade.diff z).hasDerivAt.sub (j.lift.grade.diff z).hasDerivAt).deriv.symm

lemma reflect (f : Grade (!a) F r) : Grade a (conj ∘ F ∘ conj) r := by
  constructor
  · intro z
    simpa using (f.diff (conj z)).conj_conj
  intro δ hδ
  obtain ⟨θ,C,N,p,j,k,h⟩ := f.bound δ hδ
  refine ⟨θ,C,N,p,j,k,fun x hx y hy => ?_⟩
  have b : conj (pt a x y) = pt (!a) x y := by cases a <;> simp [coord,tangent]
  simpa [b] using h x hx y hy

lemma Jet.flip (h : Jet (!a) r W) : Jet a r (fun x => conj (W x)) := by
  apply Jet.of_lift (F:=conj ∘ extend W ∘ conj)
  · exact ⟨reflect h.lift.grade,fun t ht => by
      simp [show conj (LogPlane.edge t) = LogPlane.edge t by simp [LogPlane.edge],h.lift.real _ ht]⟩
  apply (reflect h.slope).congr
  intro z
  simp

lemma Jet.clock (a : Bool) (s : ℂ) : Jet a 0 (Bulk.power s) := by
  apply Jet.of_lift (F:=fun z => exp (s*z))
  · refine ⟨timePower a s,fun t ht => ?_⟩
    rw [Bulk.power,cpow_def_of_ne_zero (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'),LogPlane.edge,
      ← ofReal_log (neg_pos.mpr ht).le,mul_comm]
  apply ((timePower a s).scale s).congr
  intro z
  simpa [mul_comm] using (((hasDerivAt_id' z).const_mul s).cexp).deriv.symm

theorem Response.jet {V : Bool → Wave} {A : ℂ} (hk : 0<k)
    (hs : ∀ b, Lift b r (V b) (S b)) (hr : r<0)
    (h : Response p k a S A W (max 0 (k+r))) : Jet a (max 0 (k+r)) W := by
  obtain ⟨B,f,_⟩ := h.solution
  apply Jet.of_lift f
  have u := graded hk hs p a hr B
  have v := u.differentiated (le_max_left _ _) (k:=k) (m:=p.m)
    (((hs a).grade.mono (hr.le.trans (le_max_left _ _))).congr
      fun z => (green_driven p hk a (fun b => (hs b).grade.diff) B z).symm)
  exact (v.scale A).congr fun z => ((u.diff z).hasDerivAt.const_mul A).deriv.symm

variable (hp : Physical p P) (ha : p.α≠0)
include hp ha

theorem soft_jet (hk : 0<k) (a : Bool) : Jet a 0 (removed p P a k) := by
  have h := soft_all hp ha hk a
  have h' : Response p k a (soft p k) (pref p) (removed p P a k) (max 0 (k+-k)) := by
    rwa [add_neg_cancel,max_self]
  simpa only [add_neg_cancel,max_self] using
    h'.jet hk (fun b => soft_lift p b hk) (neg_lt_zero.mpr hk)

theorem hard_jet (hi : 0<mag i) (a : Bool) : Jet a 0 (ExchangeBox.rawLimit p i a) := by
  apply (soft_jet hp ha hi (!a)).flip.congr
  intro x hx
  exact (ExchangeBox.line_limit hp hi a hx).2.symm

theorem centered_jet (hk : 0<k) (a : Bool) : Jet a 0 (fun t => Triad.centered p a t k) := by
  have v := (Jet.clock a (ix (-p.l))).scale (pref p * SoftRetarded.weight (-p.l) p.m I (extNorm k))
  apply (((soft_jet hp ha hk a).sub v).scale ((softScale p k)⁻¹ / pref p)).congr
  intro t ht
  rw [Triad.centered_eq hp a ht hk,measured,External.particular,localTerm]
  ring

end MWZ.BDOrderBC
