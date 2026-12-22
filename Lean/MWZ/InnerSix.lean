module
public import MWZ.InnerMeasure
/-! Convergence after combining the two late-vertex branches and both orientations. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Inner
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded
open MWZ.Span MWZ.Wedge
variable (p : Model) {i j k l : Vec} (hi : 0<mag i) (hj : 0<mag j) (q : Bool)
    {a e : ℝ} (ha : a<0) (eq : mag i = mag j) (he : 0<e) (he' : e≤1)
    (hk : 0<mag k) (hl : 0<mag l) (s : Signs 1)

open MWZ.Strip MWZ.Order
variable {F G : ℝ × ℝ → ℂ}
lemma finishes.add (f : finishes F) (g : finishes G) : finishes (fun x => F x + G x) := by
  unfold finishes at *
  filter_upwards [f,g] with h d n using d.add n
lemma finishes.sub (f : finishes F) (g : finishes G) : finishes (fun x => F x - G x) := by
  unfold finishes at *
  filter_upwards [f,g] with h d n using d.sub n
lemma finishes.scale (f : finishes F) (c : ℝ → ℂ) : finishes (fun x => c x.1 * F x) := by
  unfold finishes at *
  filter_upwards [f] with h d using d.scale (c h)
lemma finishes.congr (f : finishes F) (E : ∀ᶠ x in joint, F x = G x) : finishes G := by
  unfold finishes at *
  filter_upwards [f,E.curry] with h d m using d.same m
lemma combined {ι : Type} [Fintype ι] {f : ι → ℝ × ℝ → ℂ} (d : ∀ i, finishes (f i)) :
    finishes (fun x => ∑ i, f i x) := by
  unfold finishes at *
  filter_upwards [eventually_all.mpr d] with h m using Inner.sum _ (fun i b => f i (h,b)) (fun i _ => m i)

include hk hl he he' eq in

lemma sum_signs :
    finishes (fun x : ℝ × ℝ => Mean.cycle p q x.1 * Even.stripRow p q hi hj ha k l e x -
        diameter x.1 * full p q i j k l e x.2)  := by
  have m := (Inner.each p hi hj q ha eq he he' hk hl ![true]).add
    (Inner.each p hi hj q ha eq he he' hk hl ![false])
  apply m.congr
  filter_upwards [start,both.eventually (Ioo_mem_nhdsLT ha)] with x hx v
  simp only [Even.stripRow,against,Window.Late.splitSigns,Window.Late.emptySigns,Fintype.sum_bool,
    Strip.full,← Strip.chart p hi hj q ha _ k l e hx v.1,Strip.integral,diameter]
  rw [mul_add (Mean.cycle _ _ _),mul_add ((x.1:ℂ)^(3/2:ℂ))]
  rw [sub_add_sub_comm]
  rfl

variable {K : Mom} (h0 : 0<mag (K 0)) (h1 : 0<mag (K 1))
    (h2 : 0<mag (K 2)) (h3 : 0<mag (K 3)) (al : mag (K 0)=mag (K 1))

include h0 h1 h2 h3 al he he' ha in
theorem sixth :
    finishes (fun x => Even.strip p K a e x.2 x.1 - (x.1:ℂ)^6 * allSigns p K e x.2) := by
  have m := combined (fun q => Inner.sum_signs p h0 h1 q ha al he he' h2 h3)
  apply (m.scale (fun h => (h:ℂ)^(9/2:ℂ))).congr
  filter_upwards [start] with x hx
  simp only [Even.strip,dite_eq_left h0,dite_eq_left h1,dite_eq_left ha,allSigns,
    Finset.sum_sub_distrib,← Finset.mul_sum,← diameter_eq hx.1,mul_assoc,← mul_sub]
end MWZ.Inner
