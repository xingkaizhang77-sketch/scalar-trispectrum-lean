module
public import MWZ.BoundaryFlatLimit
public import MWZ.BDOrderAJoin
public import MWZ.BoundaryCollapsed
/-! The pre-reduction contour arm and the selected collapsed tree. Matching at fixed negative closing time precedes late extraction and the soft limit. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BoundaryFlat
open MWZ.LogPlane MWZ.Window MWZ.BDOrderA
open MWZ.Switching (trace)
set_option maxHeartbeats 900000
open MWZ.BDOrderBC MWZ.Spectrum
variable {w : Cutoffs} {p : Model} {j : Vec} {k m v θ : ℝ}

include p in
theorem linked (hj : 0<mag j) : Native.linked Native.realBefore raw p j := by
  intro q a u
  have hv : (FiniteCollapsed.index p.m u)^2 = p.m^2 := by cases u <;> simp [FiniteCollapsed.index]
  exact Native.link_exact p hj q a hv _ (limit_gap p hj q a hv)

end MWZ.BoundaryFlat

namespace MWZ.BoundaryAgreement
open MWZ.Spectrum MWZ.BDOrderA MWZ.Orders MWZ.Window
variable {p : Model} {K : Mom} {s : ℝ} {P : Bool → Wave}

def restore (p : Model) (K : Mom) (s : ℝ) : Orders.Field :=
  fun e w => General.Protocol.two (A.independent e w) p K s

def pure (p : Model) (K : Mom) (s : ℝ) : Orders.Field :=
  fun θ w => rays p K s θ w + Native.purePair BoundaryFlat.raw p K s θ w

theorem addBack (hp : External.Physical p P) (ha : p.α≠0)
    (cfg : LogPlane.legal K) :
    BDOrderBC.Rel (restore p K s) (Native.purePair BoundaryFlat.raw p K s) :=
  Native.linked_original hp ha cfg (fun n l => BoundaryFlat.linked (cfg n l))

theorem rawSignal (hp : External.Physical p P) (ha : p.α≠0)
    (cfg : LogPlane.legal K) (i : A.Inspection p K s)
    (b : ∀ θ, 0<θ → θ≤1 → Comparison p K s θ) :
    Joint (A.fromTree p K s) (pure p K s) (General.read p K s) := by
  apply joint_compare i.tree
  have r := addBack (s:=s) hp ha cfg
  refine eventually_prod_iff.mpr ⟨_,r.and (Ioc_mem_nhdsGT one_pos),_,
    Ioo_mem_nhdsLT neg_one_lt_zero,?_⟩
  intro θ h t u
  obtain ⟨_,⟨L,v,k⟩,j⟩ := finite_surface (b θ h.2.1 h.2.2) i.recovery u
  obtain ⟨_,⟨M,y,w⟩,m⟩ := h.1 t u.2
  refine ⟨_,⟨_,v.add y,?_⟩,j.add m⟩
  filter_upwards [k,w] with e z a
  apply (z.add a).congr'
  filter_upwards [eventually_lt_atBot (0:ℝ)] with T hT
  simp only [A.fromTree,GeneralDiff.difference,restore,Tilt.sampled,
    dite_eq_left (And.intro hT u.2)]
  rw [i.recovery.full,i.recovery.split]
  unfold General.rest
  abel

def actual (p : Model) (K : Mom) (s : ℝ) :=
  limUnder pos0 fun θ => limUnder future (Orders.past (pure p K s θ))

lemma Joint.val {X Y : Orders.Field} {z : ℂ} (h : Joint X Y z) :
    Tendsto (fun θ => limUnder future (Orders.past (Y θ))) pos0 (𝓝 z) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [h.contour] with θ hθ
  obtain ⟨L,r,c⟩ := hθ
  exact (r.congr' (c.mono (fun _ i => i.limUnder_eq.symm)) :
    Tendsto (Orders.past (Y θ)) future (𝓝 z)).limUnder_eq.symm

structure Fixed (p : Model) (K : Mom) (s : ℝ) : Prop where
  controls : A.Inspection p K s
  original : ∀ θ, 0<θ → θ≤1 → Comparison p K s θ
  returned : Joint (restore p K s) (Native.purePair BoundaryFlat.raw p K s) (General.rect p K s)
  all : Joint (A.fromTree p K s) (pure p K s) (General.read p K s)
  reference : ∀ n : ℕ, n<4 → ∀ q a u (w : Cutoffs), w.a<w.b →
    BoundaryFlat.armAt (LogPlane.straight w) p (K n) q a (FiniteCollapsed.index p.m u) =
      MWZ.Local.fp p (-(K n)) (K n) q w a (FiniteCollapsed.index p.m u)
  physical : actual p K s = General.read p K s

structure FullA (D : Central.Data) (p : Model) (X : ℝ → Mom) : Prop where
  ends : ∀ᶠ s in pos0, Fixed p (X s) s
  noError : ∀ θ : ℝ → ℝ, (∀ᶠ s in pos0, θ s ∈ Ioc (0:ℝ) 1) →
    Tendsto (fun s => removed p (X s) s (θ s)) pos0 (𝓝 0)
  hard : Tendsto (fun s => actual p (X s) s - General.actual p (X s) s) pos0 (𝓝 0)
  wave : ∀ n, Tendsto (fun s => actual p (X s) s - Central.A (General.setS D s) p n)
    pos0 (𝓝 0)

variable {D : Central.Data} {X : ℝ → Mom} {g : Action.Grad} {pot : Wave}

theorem physicalA (h : General.Verified D p g pot) (ha : p.α≠0) (hl : 0<p.l)
    (x : General.Path D.k D.t X) : FullA D p X := by
  obtain ⟨_,hp⟩ := External.produce p hl
  obtain ⟨_,_,hd,_,cfg⟩ := x.band D.hk D.ht
  have m := h.paths.anyCollapsed X x
  have f : ∀ᶠ s in pos0, Fixed p (X s) s := by
    filter_upwards [cfg,A.all hp ha D.hk D.ht x m,(from_general D p X h x).angle] with s c i b
    have y := c.legal hd
    have a := rawSignal hp ha y i b
    refine ⟨i,b,of_rel (addBack hp ha y) i.restore,a,?_,a.val.limUnder_eq⟩
    intro n hn q z u w hw
    exact BoundaryFlat.realAt p (y n hn) q z (by cases u <;> simp [FiniteCollapsed.index]) hw
  refine ⟨f,(collapsed h x).2,m.varying.congr' ?_,fun n => (h.paths.A X x n).congr' ?_⟩
  all_goals filter_upwards [f] with s i using congrArg (· - _) i.physical.symm

end MWZ.BoundaryAgreement
