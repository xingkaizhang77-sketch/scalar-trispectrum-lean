module
public import MWZ.ShoreTail
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! All ordered terms. The entire obstruction to a fixed endpoint limit is an analytic sixth power. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
variable (p : Model) (q : Bool) {s t : Vec} (ss : 0<mag s) (st : 0<mag t)
    {δ : ℝ} (hd : 0<δ) (hd' : δ≤1)
variable {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l)

lemma zero_sign (p : Model) (q : Bool) (k l s t : Vec) (δ b : ℝ) :
    Strip.full p q k l s t δ b = Strip.coeff p q ![true] k l s t δ b := by
  have z : Strip.coeff p q ![false] k l s t δ b = 0 := by
    simp [Strip.coeff,Strip.primitive,Strip.late,Tilt.tilt,Even.mask]
  rw [Strip.full,z,add_zero]

include ss st hd hd' hl eq in
theorem last :
    Good (fun x => tail p q hl eq s t δ (.inl none) x -
      Strip.diameter x.1 * Strip.full p q k l s t δ x.2) := by
  have hk : 0<mag k := eq.symm ▸ hl
  have ha : (-1:ℝ)<0 := by norm_num
  have r := single p q ss st hd hd' hl eq
  have j := integrated p q ss st hd hd' hl eq
  have a : Good (fun x : ℝ × ℝ => (∫ u in (-1:ℝ)..x.2, Strip.integr p hk hl q ha ![true] s t δ x u) -
      Strip.diameter x.1 * Strip.coeff p q ![true] k l s t δ x.2) :=
    ⟨Strip.future_part p hk hl q ha eq hd hd' ss st ![true],
     Inner.future_part p hk hl q ha eq hd hd' ss st ![true]⟩
  apply ((r.small.add a).add j.1).congr
  filter_upwards [eventual,j.2,(Wedge.early ha |>.comp Wedge.ht).eventually
    (eventually_le_atBot (-1))] with x hx jx d
  have u := (Strip.integr_reg p hk hl q ha eq ![true] s t δ (x:=x) ⟨hx.1.1,hx.2.2⟩).mono
    (Icc_subset_Icc_left (show -1/x.1≤-1 from d))
  rw [chart p q hl eq s t δ ⟨hx.1.1,hx.2.2⟩ hx.2.1.le hx.1.2.le,
    intervalIntegral.integral_add (u.intervalIntegrable_of_Icc hx.2.1.le) jx,zero_sign]
  abel

include ss st hd hd' hl eq in
theorem ordered :
    Good (fun x => (∑ z, tail p q hl eq s t δ z x) -
      Strip.diameter x.1 * Strip.full p q k l s t δ x.2) := by
  classical
  let U := Finset.univ.erase (Sum.inl none : Order.Tag)
  have h : ∀ z ∈ U, Good (tail p q hl eq s t δ z) :=
    fun z hz => regular_tag hd p q hl eq ss st hd' z (Finset.mem_erase.mp hz).1
  have g : Good (fun x => ∑ z ∈ U, tail p q hl eq s t δ z x) := by
    constructor
    · simpa using tendsto_finsetSum U (fun z hz => (h z hz).near)
    unfold Inner.finishes
    have v : ∀ᶠ h₀ : ℝ in pos0, ∀ z ∈ U, Inner.has (fun b => tail p q hl eq s t δ z (h₀,b)) := by
      rw [eventually_all_finset]
      exact fun z hz => (h z hz).fixed
    filter_upwards [v] with h₀ hv using Inner.sum U (fun z b => tail p q hl eq s t δ z (h₀,b)) hv
  apply (g.add (last p q ss st hd hd' hl eq)).congr
  filter_upwards with x
  rw [← add_sub_assoc]
  exact congrArg (fun y => y - _) (Finset.sum_erase_add _ _ (Finset.mem_univ (.inl none : Order.Tag)))
end MWZ.Shore
