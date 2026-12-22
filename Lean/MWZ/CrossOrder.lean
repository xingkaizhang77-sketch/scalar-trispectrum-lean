module
public import MWZ.CrossExtra
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Cross
open MWZ.Window MWZ.Window.Late
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
open MWZ.Moment (path)
open MWZ.Shore (Ready grouped cell masks growth_mask arc fibre power_phase masks_add signed across)
variable (p : Model) (q : Bool) {s t : Vec} (ss : 0<mag s) (st : 0<mag t)
variable {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l)

include ss st hl eq in
theorem last :
    ∀ᶠ m : ℕ in atTop, ∀ c : ℝ, 0<c →
    near (fun x => Shore.tail p q hl eq s t (Moment.path m c x.1) (.inl none) x -
      Strip.diameter x.1 * Strip.full p q k l s t (Moment.path m c x.1) x.2) := by
  have hk : 0<mag k := eq.symm ▸ hl
  have ha : (-1:ℝ)<0 := by norm_num
  filter_upwards [single p q ss st hl eq] with m h c hc
  have r := h c hc
  have j := integrated p q ss st hl eq (m:=m) hc
  have a : near (fun x : ℝ × ℝ => (∫ u in (-1:ℝ)..x.2,
      Strip.integr p hk hl q ha ![true] s t (Moment.path m c x.1) x u) -
      Strip.diameter x.1 * Strip.coeff p q ![true] k l s t (Moment.path m c x.1) x.2) :=
    future_part p hk hl q ha eq ss st ![true] hc
  apply ((r.small.add a).add j.1.near).congr
  filter_upwards [Shore.eventual,j.2,(Wedge.early ha |>.comp Wedge.ht).eventually
    (eventually_le_atBot (-1))] with x hx jx d
  have u := (Strip.integr_reg p hk hl q ha eq ![true] s t (Moment.path m c x.1)
    (x:=x) ⟨hx.1.1,hx.2.2⟩).mono (Icc_subset_Icc_left (show -1/x.1≤-1 from d))
  rw [Shore.chart p q hl eq s t (Moment.path m c x.1) ⟨hx.1.1,hx.2.2⟩ hx.2.1.le hx.1.2.le,
    intervalIntegral.integral_add (u.intervalIntegrable_of_Icc hx.2.1.le) jx,Shore.zero_sign]
  abel

-- Sum all later tags and remove the sixth-power term at the moving rate.
include ss st hl eq in
theorem ordered :
    ∀ᶠ m : ℕ in atTop, ∀ c : ℝ, 0<c →
    near (fun x => (∑ z, Shore.tail p q hl eq s t (Moment.path m c x.1) z x) -
      Strip.diameter x.1 * Strip.full p q k l s t (Moment.path m c x.1) x.2) := by
  classical
  filter_upwards [last p q ss st hl eq,eventually_gt_atTop 96] with m j hm c hc
  let U := Finset.univ.erase (Sum.inl none : Order.Tag)
  have h : ∀ z ∈ U, near (fun x => Shore.tail p q hl eq s t (Moment.path m c x.1) z x) :=
    fun z hz => regular_tag hc p q hl eq ss st hm z (Finset.mem_erase.mp hz).1
  have g : near (fun x => ∑ z ∈ U, Shore.tail p q hl eq s t (Moment.path m c x.1) z x) := by
    unfold near at *
    simpa using tendsto_finsetSum U (fun z hz => h z hz)
  apply (g.add (j c hc)).congr
  filter_upwards with x
  rw [← add_sub_assoc]
  exact congrArg (fun y => y - _) (Finset.sum_erase_add _ _ (Finset.mem_univ (.inl none : Order.Tag)))

end MWZ.Cross
