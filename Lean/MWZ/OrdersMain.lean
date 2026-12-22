module
public import MWZ.OrdersReference
public import MWZ.GeneralMain

/-! The same fixed-momentum physical quantities in all four endpoint
orders. Each nested source keeps its own integration prescription. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum MWZ.Window MWZ.External
open ExchangeSingle (total)

def Four (F : Field) (x : ℂ) := Proven F x ∧ Twice pos0 pos0 (fun e r => F e (diagonal r)) x
theorem Proven.four {F : Field} {x : ℂ} (p : Proven F x) : Four F x := ⟨p,p.linked⟩

def single (D : Central.Data) (p : Model) (Y : ℝ → Mom) (q : ℝ) :=
    B.totalAt p p.BG (Y q) (D.x/ExchangeSingle.total D) (D.y/ExchangeSingle.total D) (D.z/ExchangeSingle.total D) q
def squeezed (p : Model) (i j s : ℝ → Vec) :=
    ExchangeGradient.integrated p p.BG i j s (ExchangeSqueezed.integratedU p p.BG i j s)

variable (D : Central.Data) (p : Model) (g : Action.Grad) (pot : Wave)

structure Verified : Prop where
  general : General.Verified D p g pot
  free : ∀ i, 0<mag i → ∀ q a x, x<0 → Ribbon (fun w => lineAt w p i q a x)
    (limUnder SoftRetarded.endFilter (fun w => lineAt w p i q a x))
  soft : ∀ q, 0<q → ∀ a t, t<0 → Ribbon (Attach.endline p a t q)
    (limUnder SoftRetarded.endFilter (Attach.endline p a t q))
  collapsed : ∀ X, General.Path D.k D.t X → ∀ᶠ q in pos0,
    A.Inspection p (X q) q ∧ (∀ n, Reference.retained p (X q) n) ∧
      Four (A.fromTree p (X q) q) (General.read p (X q) q)
  reference : ∀ n q, 0<q → Reference.Inspection p (Central.shape D) n q
  singleSoft : ∀ X s, GeneralB.Path D X s → ∀ᶠ q in pos0,
    let Y := GeneralB.frame X s
    B.Inspection p p.BG (Y q) q ∧ Matched (single D p Y q) (GeneralB.sum D p Y q) ∧
      Four (single D p Y q) (limUnder pos0 (GeneralB.sum D p Y q))
  threePoint : ∀ R i j s, 0<R → ExchangeSqueezed.Moving R i j s → ∀ᶠ q in pos0,
    C.Inspection p p.BG i j s q ∧ Matched (C.totalAt p p.BG i j s q) (squeezed p i j s q) ∧
      Four (C.totalAt p p.BG i j s q) (limUnder pos0 (squeezed p i j s q))

theorem verify (hg : g 0 = -1) (ha : p.α≠0) (hl : 0<p.l) : Verified D p g pot := by
  have v := General.verify D p g pot hg ha hl
  obtain ⟨f,u,h,bg,_⟩ := v.paths.built.tree.background
  obtain ⟨_,hp⟩ := produce p hl
  refine ⟨v,fun _ hi q a _ hx => line hp hi q a hx,?_,?_,
    fun n q hq => Reference.all p n q D.hk D.ht ha hq,?_,?_⟩
  · intro q hq a t ht
    exact line hp (by rwa [Triad.radial hq] : 0<mag (Triad.ray q)) false a ht
  · intro X m
    filter_upwards [A.all hp ha D.hk D.ht m (v.paths.anyCollapsed X m),
      Reference.moved p D.hk D.ht m] with q a b
    exact ⟨a,b,a.tree.four⟩
  · intro X s m
    filter_upwards [B.all v.paths ha hl m,v.endsB X s m] with q a b
    have t := B.complete (q:=q) (GeneralB.frame X s)
      (D.x/ExchangeSingle.total D) (D.y/ExchangeSingle.total D) (D.z/ExchangeSingle.total D) b a
    exact ⟨a,t,t.orders.four⟩
  intro R i j s hR c
  have t := C.complete h hp ha hR c
  rw [bg] at t
  filter_upwards [t] with q a using ⟨a.1,a.2,a.2.orders.four⟩

theorem main (hg : g 0 = -1) (ha : p.α≠0) (hl : 0<p.l) :
    Verified D p g pot ∧
    (∀ n : ℝ, 0<n → Verified D (Central.scale p n) g pot) ∧
    (p.m < p.l → ∀ K, Central.route D K → ∀ j, Central.Leading D p K j) := by
  refine ⟨verify D p g pot hg ha hl,?_,(General.main D p g pot hg ha hl).2.2⟩
  intro n hn
  apply verify D _ g pot hg
  · simpa only [Central.scale,dite_eq_left hn] using ha
  · simpa only [Central.scale,dite_eq_left hn] using mul_pos hn hl

end MWZ.Orders
