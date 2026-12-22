module
public import MWZ.ExchangeArmPair
public import MWZ.ExchangeDirectSplit
public import MWZ.ExchangeSqueezedPathWholeBase
/-! Squeezed direct term. The actual ordered Wick finite part, measured
after removing the switch, has the Mellin coefficient of Appendix C. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeArm
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.ExchangeDirect MWZ.ExchangeSqueezed
open MWZ.ExchangeAbel (Reads Terminal terminal)
open Clock.Bulk.SoftRetarded (softError)
variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave}
  {i j s : ℝ → Vec} {R q x e v : ℝ} (h : EOM p g pot f u) (hp : Physical p P)
  (ha : p.α ≠ 0) (hR : 0<R) (c : Moving R i j s) (hv : v^2=p.m^2)

def weight (p : Model) (i j : ℝ → Vec) (a : Bool) (q e : ℝ) :=
  two p a (mag (i q)) (mag (j q)) e

def sumProj (p : Model) (i j : ℝ → Vec) (v q e : ℝ) :=
  (∫ t in Iio (0:ℝ), weight p i j false q e t * Attach.wave p v t) +
  (∫ t in Iio (0:ℝ), weight p i j true q e t * Attach.wave p v t)

def sumErr (p : Model) (P : Bool → Wave) (i j : ℝ → Vec) (q e : ℝ) :=
  (∫ t in Iio (0:ℝ), weight p i j false q e t * softError p.l p.m p.c (P false) q t) +
  (∫ t in Iio (0:ℝ), weight p i j true q e t * softError p.l p.m p.c (P true) q t) -
   normC (i q) (j q) * ExchangeReference.readout p q

def OrderedDirect (p : Model) (B : ℂ) (i j s : ℝ → Vec) (R v : ℝ) : Prop :=
  (∀ᶠ q in pos0, ∀ e : ℝ, 0<e →
     Tendsto (partialC p B i j s e q) Tilt.ends (𝓝 (readC p B i j s e q))) ∧
  Terminal (fun q e => readC p B i j s e q) v (directValue p R v)

variable (W : ∀ a, ExchangeLate.Whole p P a (two p a R R) (weight p i j a))
include W hp ha hR hv in
lemma sumProj_reads : Reads (sumProj p i j v) (directValue p R v) := by
  have m := (((W false).coeff v).add ((W true).coeff v)).add
    (ExchangeAbel.undamped (abel_pair hp ha hR hv))
  rw [zero_add,zero_add] at m
  apply m.congr
  exact .of_forall fun q => .of_forall fun e => by simp only [sumProj,projected]; ring

include W hp ha hR c in
lemma sumErr_reads : Reads (sumErr p P i j) 0 := by
  have d : Tendsto (ExchangeReference.readout p) pos0 (𝓝 0) := by
    apply (ExchangeReference.absent p (ExchangeReference.constant p)
      (ExchangeReference.residue p)).congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (ExchangeReference.contact_limit hp ha hq).limUnder_eq.symm
  have f := (((W false).error).add (W true).error).sub
    (ExchangeAbel.frozen ((bounds hR c.scale c.swap.scale).1.mul d))
  rw [zero_add,mul_zero,sub_zero] at f
  exact f

include h hp ha hR c hv W in
theorem limitC : OrderedDirect p (f 0) i j s R v := by
  have m : 0<p.m := Action.mu_pos p.principal
  have n : v ≠ 0 := by intro t; rw [t] at hv; nlinarith
  have r := crossed h hp ha hR c
  refine ⟨r.mono fun q t e he => by rw [readC,(t e he).limUnder_eq]; exact t e he,?_⟩
  apply terminal n (sumProj_reads hp ha hR hv W)
    (sumProj_reads hp ha hR ((neg_sq v).trans hv) W) (sumErr_reads hp ha hR c W)
  filter_upwards [r,self_mem_nhdsWithin] with q t hq
  filter_upwards [self_mem_nhdsWithin] with e he
  have m (a : Bool) : Measured p a v (weight p i j a q e) := directC hp ha hv a he
  have d (a : Bool) :
      sectionC p (mag (i q)) (mag (j q)) a e q =
      tone v q * (∫ t in Iio (0:ℝ), weight p i j a q e t * Attach.wave p v t) +
      tone (-v) q * (∫ t in Iio (0:ℝ), weight p i j a q e t * Attach.wave p (-v) t) +
      (∫ t in Iio (0:ℝ), weight p i j a q e t * softError p.l p.m p.c (P a) q t) :=
    integrated_resolve hp ha hv hq (m a)
  rw [readC,(t e he).limUnder_eq,branchC,d,d,sumProj,sumProj,sumErr]
  ring
end MWZ.ExchangeArm
