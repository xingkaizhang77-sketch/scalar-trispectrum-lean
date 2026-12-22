module
public import MWZ.TieScale
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Vanishing of every residual ordered integral after the two ends are separated. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable {n : ℕ} {b δ : ℝ} (hb : b<0) (hd : 0<δ)
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q : Bool)
variable (j : Fin n) (F : ℝ → Weight n) (G : Weight n)
  (hg : ∀ X, Order.acceptable X G) (u : ∀ a, Uniform (G a))
  (hs : ∀ h, 0<h → Scaled p q h (F h) G)

include hb hd hg u hs in
lemma each_small (a : Signs n) (i : Bool) {V : ℝ → Wave} (H : Small V) :
    Tendsto (fun h : ℝ => Rate.coeff p (a j) i *
      final (h*b) (δ/h) (F h) j (index p.m (!i)) a (V (h*b)) / (h:ℂ)^(9/2:ℂ))
      pos0 (𝓝 0) := by
  have r := ((vanishes hb hd hg u j (index p.m (!i)) a H).const_mul (Rate.coeff p (a j) i)).norm
  rw [mul_zero,norm_zero] at r
  apply squeeze_zero_norm' _ r
  filter_upwards [self_mem_nhdsWithin] with h hx
  have hh := mem_Ioi.mp hx
  have g : (h:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hh.ne'))
  rw [pull p q i j hh hb (hs h hh),Join.normPhase,mul_assoc ((h:ℂ)^(9/2:ℂ)),
    mul_left_comm,mul_div_cancel_left₀ _ g,norm_mul,norm_mul,Spectrum.unit p q i hh,one_mul,norm_mul]
    
include hb hd hg u hs hl eq in
lemma last_small :
    Tendsto (fun h : ℝ =>
      (remainder p k l q (h*b) (δ/h) (F h) j +
        pairEnd p hl eq q (h*b) (δ/h) (F h) j) / (h:ℂ)^(9/2:ℂ)) pos0 (𝓝 0) := by
  have t {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) :=
    tendsto_finsetSum Finset.univ fun y _ => tendsto_finsetSum Finset.univ fun a _ =>
      tendsto_finsetSum Finset.univ fun i _ =>
        each_small hb hd p q j F G hg u hs a i (edge_small p hl eq q y (a j) (index p.m i))
  have d := tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun i _ =>
    each_small hb hd p q j F G hg u hs a i
      (residue_small p hl eq q (a j) (index p.m i) (Moving.ne p (Flux.index_sq i p)))
  simpa only [remainder,pairEnd,tailPair,add_div,Finset.sum_div,Finset.sum_const_zero,add_zero]
    using d.add ((t (eq.symm ▸ hl) eq.symm).add (t hl eq))

end MWZ.Tie

