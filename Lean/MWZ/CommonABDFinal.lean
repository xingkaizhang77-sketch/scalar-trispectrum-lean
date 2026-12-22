module
public import MWZ.CommonABDArm
/-! Both physical arms and the complete 12|34 remainder now use one
real final slice. Only the initial integrations of the moving nested
propagators are performed before their outer time integrals. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonA
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.External MWZ.BDOrderBC MWZ.FiniteCollapsed
open MWZ.Orders (Proven)
open MWZ.General MWZ.BDOrderA
open MWZ.BoundaryAgreement (Joint joint_compare finite_surface)
variable {p : Model} {P : Bool → Wave} {K : Mom} {s : ℝ}
set_option maxHeartbeats 1200000

def added (p : Model) (K : Mom) (s : ℝ) : Orders.Field :=
  fun e w => Protocol.two (shared e w) p K s

lemma restored (hp : Physical p P) (cfg : LogPlane.legal K) (i : Orders.A.Inspection p K s) :
    Proven (added p K s) (General.rect p K s) := by
  have left := shared_arm hp (cfg 0 (by decide)) (cfg 1 (by decide)) i.fixed.left i.left
  have right := shared_arm hp (cfg 2 (by decide)) (cfg 3 (by decide)) i.fixed.right i.right
  let F (i j : Vec) (q : Bool) (e : ℝ) (x : ℝ × ℝ) :=
    weighted s p.m (Protocol.hard (shared e x) p i j q)
  have t {i j : Vec} (k : checkedArm p i j) (q b a : Bool) :
      Proven (fun e x => F i j q e x b a) (weighted s p.m (General.side p i j q) b a) := by
    simp only [F,Split.weighted,Fintype.sum_bool]
    exact ((k q a true).scale _).add ((k q a false).scale _)
  have y (q : Bool) := Orders.A.tensor_eval (F (K 0) (K 1) q) (F (K 2) (K 3) (!q)) _ _
    (flipAt K) (t left q) (t right (!q))
  unfold added Protocol.two General.rect General.combine
  simp only [Fintype.sum_bool]
  exact (y true).add (y false)

def raysPair (p : Model) (K : Mom) (s : ℝ) : Orders.Field := fun θ w =>
  General.combine p K s (fun q a v => raySide p (K 0) (K 1) q a v θ w)
    (fun q a v => raySide p (K 2) (K 3) q a v θ w)

lemma add_rel (hp : Physical p P) (ha : p.α≠0) (cfg : LogPlane.legal K)
    (i : Orders.A.Inspection p K s) :
    Rel (added p K s) (raysPair p K s) := by
  have left := linkSide hp ha (cfg 0 (by decide)) (cfg 1 (by decide)) i.fixed.left
  have right := linkSide hp ha (cfg 2 (by decide)) (cfg 3 (by decide)) i.fixed.right
  let F (i j : Vec) (q : Bool) (e : ℝ) (w : ℝ × ℝ) :=
    weighted s p.m (Protocol.hard (shared e w) p i j q)
  let G (i j : Vec) (q : Bool) (θ : ℝ) (w : ℝ × ℝ) :=
    weighted s p.m (fun a v => raySide p i j q a v θ w)
  have t {i j : Vec} (k : rayLinked p i j) (q b a : Bool) :
      Rel (fun θ w => F i j q θ w b a) (fun θ w => G i j q θ w b a) := by
    simp only [F,G,Split.weighted,Fintype.sum_bool]
    exact Native.plus (Native.scale (k q a true) _) (Native.scale (k q a false) _)
  have y (q : Bool) := Native.tensorRel (F (K 0) (K 1) q) (F (K 2) (K 3) (!q))
    (G (K 0) (K 1) q) (G (K 2) (K 3) (!q)) (flipAt K) (t left q) (t right (!q))
  unfold added Protocol.two raysPair General.combine
  simp only [Fintype.sum_bool]
  exact Native.plus (y true) (y false)

def pure (p : Model) (K : Mom) (s : ℝ) : Orders.Field :=
  fun θ w => BoundaryAgreement.rays p K s θ w + raysPair p K s θ w

theorem allOrders (hp : Physical p P) (cfg : LogPlane.legal K) (i : Orders.A.Inspection p K s) :
    Proven (fromTree p K s) (General.read p K s) := by
  apply (i.diff.add (restored hp cfg i)).congr
  intro e _ T b ht _ hb
  have hn : T<0 := ht.trans neg_one_lt_zero
  simp only [fromTree,added,GeneralDiff.difference,Tilt.sampled,hn,hb,and_self,dite_eq_left]
  rw [i.recovery.full,i.recovery.split]
  unfold General.rest
  abel

theorem joint (hp : Physical p P) (ha : p.α≠0) (cfg : LogPlane.legal K)
    (v : BoundaryAgreement.Fixed p K s) :
    Joint (fromTree p K s) (pure p K s) (General.read p K s) := by
  have i := v.controls
  apply joint_compare (allOrders hp cfg i)
  have r := add_rel hp ha cfg i
  refine eventually_prod_iff.mpr ⟨_,r.and (Ioc_mem_nhdsGT one_pos),_,
    Ioo_mem_nhdsLT neg_one_lt_zero,?_⟩
  intro θ h t u
  obtain ⟨_,⟨L,d,k⟩,j⟩ := finite_surface (v.original θ h.2.1 h.2.2) i.recovery u
  obtain ⟨_,⟨M,y,w⟩,m⟩ := h.1 t u.2
  refine ⟨_,⟨_,d.add y,?_⟩,j.add m⟩
  filter_upwards [k,w] with e z a
  apply (z.add a).congr'
  filter_upwards [eventually_lt_atBot (0:ℝ)] with T hT
  simp only [fromTree,GeneralDiff.difference,added,Tilt.sampled,
    dite_eq_left (And.intro hT u.2)]
  rw [i.recovery.full,i.recovery.split]
  unfold General.rest
  abel

def value (p : Model) (K : Mom) (s : ℝ) :=
  limUnder pos0 fun θ => limUnder future (Orders.past (pure p K s θ))

structure Common (D : Central.Data) (p : Model) (X : ℝ → Mom) : Prop where
  atFixed : ∀ᶠ s in pos0, Joint (fromTree p (X s) s) (pure p (X s) s) (General.read p (X s) s)
  physical : ∀ᶠ s in pos0, value p (X s) s = General.read p (X s) s
  wave : ∀ n, Tendsto (fun s => value p (X s) s - Central.A (General.setS D s) p n)
    pos0 (𝓝 0)

theorem full {D : Central.Data} {X : ℝ → Mom} {g : Action.Grad} {pot : Wave}
    (h : General.Verified D p g pot) (ha : p.α≠0) (hl : 0<p.l)
    (x : General.Path D.k D.t X) : Common D p X := by
  obtain ⟨_,hp⟩ := External.produce p hl
  obtain ⟨_,_,hd,_,cfg⟩ := x.band D.hk D.ht
  have g := BoundaryAgreement.physicalA h ha hl x
  have b : ∀ᶠ s in pos0, Joint (fromTree p (X s) s) (pure p (X s) s) (General.read p (X s) s) := by
    filter_upwards [cfg,g.ends] with s u v using joint hp ha (u.legal hd) v
  have f : ∀ᶠ s in pos0, value p (X s) s = General.read p (X s) s :=
    b.mono fun _ y => y.val.limUnder_eq
  refine ⟨b,f,fun n => (h.paths.A X x n).congr' ?_⟩
  filter_upwards [f] with s y using congrArg (· - _) y.symm

end MWZ.CommonA
