module
public import MWZ.BoundaryAgreement
public import MWZ.OrdersDiff
public import MWZ.BDOrderAMain

/-! Collapsed central-line remainder, before adding back the two hard ends.
Both terms in "rays" use tilted contours without an auxiliary real switch.
The geometric sequence is a probe of the central mode at fixed physical K;
it is not the external soft limit on X. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.BoundaryAgreement
open MWZ.Window MWZ.Orders MWZ.Spectrum MWZ.BDOrderA
open MWZ.ExchangeDiff (surface closing)

def referenceRay (p : Model) (K : Mom) (s θ t : ℝ) :=
  limUnder atTop fun n =>
    limUnder atBot (contour (surface (-t)) p K θ (Sector.shrink p.m s n) 0)

def rays (p : Model) (K : Mom) (s : ℝ) : Orders.Field :=
  fun θ z => contour (surface (-z.2)) p K θ s 0 z.1 - referenceRay p K s θ z.2

variable {p : Model} {K : Mom} {s θ t : ℝ}

lemma referenceRay_eq (b : Comparison p K s θ) (ht : t ∈ Ioo (-1:ℝ) 0) :
    referenceRay p K s θ t = anchor (surface (-t)) p K s := by
  obtain ⟨r,k⟩ := b.projection _ (neg_pos.mpr ht.2) (by linarith [ht.1])
  exact (k.congr' (r.mono fun _ a => a.limUnder_eq.symm)).limUnder_eq

lemma finite_surface (b : Comparison p K s θ) (a : General.Recovery p K s)
    (ht : t ∈ Ioo (-1:ℝ) 0) : ∃ w : ℂ,
    Twice pos0 atBot (fun e T => GeneralDiff.difference p K s e (T,t)) w ∧
    Tendsto (fun T => rays p K s θ (T,t)) atBot (𝓝 w) := by
  have ht' := neg_pos.mpr ht.2
  have u : -t≤1 := by linarith [ht.1]
  let c := surface (-t)
  have h : c.b = t := (closing ht').trans (neg_neg t)
  obtain ⟨a₁,a₂⟩ := b.subtract _ ht' u
  refine ⟨_,⟨_,((b.noSwitch _ ht' u).2.sub a₂),?_⟩,?_⟩
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with e he
    apply ((b.switchedInput c e he.1).sub (a₁ e he.1 he.2)).congr'
    filter_upwards [eventually_lt_atBot t] with T hT
    have z : Sector.clip c T = ⟨T,t,hT.trans ht.2,ht.2⟩ := by
      simp [Sector.clip,h,min_eq_left hT.le]
    change General.original (Sector.clip c T) p K e -
      General.reference (Sector.clip c T) p K s e = _
    rw [a.full,add_sub_cancel_right,z]
    simp only [GeneralDiff.difference,Tilt.sampled,dite_eq_left (And.intro (hT.trans ht.2) ht.2)]
  · simp only [rays, referenceRay_eq b ht]
    exact (b.opening c 0 le_rfl).sub_const _

def removed (p : Model) (K : Mom) (s θ : ℝ) :=
  limUnder future (Orders.past (rays p K s θ))

structure Remainder (p : Model) (K : Mom) (s : ℝ) : Prop where
  joint : Joint (GeneralDiff.difference p K s) (rays p K s) (GeneralDiff.value p K s)
  tilted : ∀ θ, 0<θ → θ≤1 →
    Twice future atBot (fun t T => rays p K s θ (T,t)) (GeneralDiff.value p K s) ∧
    removed p K s θ = GeneralDiff.value p K s

theorem remainder (b : ∀ θ, 0<θ → θ≤1 → Comparison p K s θ) (a : General.Recovery p K s)
    (z : Proven (GeneralDiff.difference p K s) (GeneralDiff.value p K s)) :
    Remainder p K s := by
  constructor
  · apply joint_compare z
    exact eventually_prod_iff.mpr ⟨_,Ioc_mem_nhdsGT one_pos,_,Ioo_mem_nhdsLT neg_one_lt_zero,
      fun {θ} m {_} ht => finite_surface (b θ m.1 m.2) a ht⟩
  · intro θ j k
    obtain ⟨L,y,h⟩ := z.switchBeforeLate
    have v : ∀ᶠ t in future, Tendsto (fun T => rays p K s θ (T,t)) atBot (𝓝 (L t)) := by
      filter_upwards [Ioo_mem_nhdsLT neg_one_lt_zero,h] with t u d
      obtain ⟨_,m,l⟩ := finite_surface (b θ j k) a u
      rw [BDOrderBC.unique d m]
      exact l
    exact ⟨⟨_,y,v⟩,(y.congr' (v.mono fun _ w => w.limUnder_eq.symm)).limUnder_eq⟩

variable {D : Central.Data} {X : ℝ → Mom} {g : Action.Grad} {pot : Wave}

/-- Only the difference, with no putative value assigned to either
unsubtracted late integral. -/
theorem collapsed (h : General.Verified D p g pot) (x : General.Path D.k D.t X) :
    (∀ᶠ s in pos0, Remainder p (X s) s) ∧
    ∀ θ : ℝ → ℝ, (∀ᶠ s in pos0, θ s ∈ Ioc (0:ℝ) 1) →
      Tendsto (fun s => removed p (X s) s (θ s)) pos0 (𝓝 0) := by
  obtain ⟨d,M,hd,hM,c⟩ := x.band D.hk D.ht
  have q := from_general D p X h x
  have v : ∀ᶠ s in pos0, Remainder p (X s) s := by
    filter_upwards [GeneralDiff.ordered p hd hM X c,(h.projected X x).2,q.angle] with s a b f
    exact remainder f b a
  refine ⟨v,fun θ k => (GeneralDiff.ready p hd hM X c).2.congr' ?_⟩
  filter_upwards [v,k] with s r b using (r.tilted _ b.1 b.2).2.symm
end MWZ.BoundaryAgreement
