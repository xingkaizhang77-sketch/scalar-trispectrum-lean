module
public import MWZ.MomentOuter
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum
open MWZ.OpenEnd MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed MWZ.Past MWZ.Window.Split

/-- Every fixed multiplier of a sufficiently slow positive path is allowed. -/
def gone (F : ℝ → ℝ → ℂ) :=
  ∀ᶠ m : ℕ in atTop, ∀ c : ℝ, 0<c → Tendsto (fun h =>
    F (path m c h) h / (h:ℂ)^(9/2:ℂ)) pos0 (𝓝 0)

lemma gone.plus {F G : ℝ → ℝ → ℂ} (f : gone F) (g : gone G) :
    gone (fun d h => F d h + G d h) := by
  filter_upwards [f,g] with m u v c hc
  simpa only [add_div,add_zero] using (u c hc).add (v c hc)

lemma summed {ι : Type} [Fintype ι] {F : ℝ → ℝ → ι → ℂ}
    (f : ∀ i, gone (fun d h => F d h i)) : gone (fun d h => ∑ i, F d h i) := by
  unfold gone at *
  filter_upwards [eventually_all.mpr f] with m u c hc
  simpa only [Finset.sum_div,Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ => u i c hc)

section
variable {n : ℕ} {b : ℝ} (hb : b<0)
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q : Bool)
variable (j : Fin n) (F : ℝ → Weight n) (G : Weight n)
  (u : ∀ a, Uniform (G a))
  (hs : ∀ h, 0<h → Tie.Scaled p q h (F h) G)
include hb u hs in
lemma cell (a : Signs n) (i : Bool) {V : ℝ → Wave} (H : decay V) :
    gone (fun d h => Rate.coeff p (a j) i *
      final (h*b) (d/h) (F h) j (index p.m (!i)) a (V (h*b))) := by
  filter_upwards [outer hb u j (index p.m (!i)) a H] with m v c hc
  have r := ((v c hc).const_mul (Rate.coeff p (a j) i)).norm
  rw [mul_zero,norm_zero] at r
  apply squeeze_zero_norm' _ r
  filter_upwards [self_mem_nhdsWithin] with h hx
  have hh := mem_Ioi.mp hx
  have g : (h:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hh.ne'))
  rw [Tie.pull p q i j hh hb (hs h hh),Join.normPhase,mul_assoc ((h:ℂ)^(9/2:ℂ)),
    mul_left_comm,mul_div_cancel_left₀ _ g,norm_mul,norm_mul,Spectrum.unit p q i hh,one_mul,norm_mul]

include hb u hs hl eq in
lemma row :
    gone (fun d h => Tie.remainder p k l q (h*b) (d/h) (F h) j +
        pairEnd p hl eq q (h*b) (d/h) (F h) j) := by
  apply gone.plus
  · unfold Tie.remainder
    apply summed
    intro a
    apply summed
    exact fun i => cell hb p q j F G u hs a i
      (direct p hl eq q (a j) (index p.m i) (Moving.ne p (Flux.index_sq i p)))
  have t {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) :
      gone (fun d h => ∑ y, tailPair p hl eq q y (h*b) (d/h) (F h) j) := by
    apply summed
    intro y
    unfold tailPair
    apply summed
    intro a
    apply summed
    exact fun i => cell hb p q j F G u hs a i (mixed p hl eq q y (a j) (index p.m i))
  exact (t (eq.symm ▸ hl) eq.symm).plus (t hl eq)
end

variable (W : Cutoffs) (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q : Bool)
variable {s t : Vec} (hs : 0<mag s) (ht : 0<mag t) (z : Order.Tag)
include hs ht in
theorem tag :
    gone (fun d h => Tie.rest p hl eq q (h*W.b) (d/h) (Mean.up h s) (Mean.up h t) z) := by
  have m {s t : Vec} (hs : 0<mag s) (ht : 0<mag t) (y : Bool) :=
    row W.hb p hl eq q 0 (fun h => Split.mixed p (Mean.up h s) (Mean.up h t) (!q) y)
      (Split.mixed p s t (!q) y) (mixed_growth p ht hs (!q) y)
      (fun _ hh a t' v => Mean.mixed p hh hs ht (!q) y a t' (v 0) (v 1))
  rcases z with x|⟨_|_,y⟩
  · exact row W.hb p hl eq q 0 (fun h => Split.direct p (Mean.up h s) (Mean.up h t) (!q) x)
      (Split.direct p s t (!q) x) (direct_growth p ht hs (!q) x)
      (fun _ hh a t' v => Mean.direct p hh hs ht (!q) x a t' (v 0))
  · exact m hs ht y
  · exact m ht hs y

end MWZ.Moment

