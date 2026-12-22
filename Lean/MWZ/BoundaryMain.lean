module
public import MWZ.BoundaryPhysicalBC
public import MWZ.OrdersMain
public import MWZ.BDOrderBCPhysical
/-! Joint analytic and real boundary values for the *specified* temporal
groupings. For B and C the inner endpoints are taken before the exterior
integrations. A separate diagonal across those layers is not assumed. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BoundaryAgreement
open MWZ.Window MWZ.Spectrum MWZ.BDOrderBC
set_option maxHeartbeats 1250000

variable (D : Central.Data) (p : Model) (g : Action.Grad) (pot : Wave)

structure Single (Y : ℝ → Mom) : Prop where
  chart : FourthResult D p Y
  joined : ∀ᶠ q in pos0, Joint (realB D p (Y q) q) (tiltedB D p (Y q) q) (valB D p Y q)
  append : ∀ K, Central.route D K → Tendsto (fun q =>
    readFourth D p Y q - q^(3/2:ℝ) *
      (Central.B (General.setR D (ExchangeSingle.total D*q)) p K).re) pos0 (𝓝 0)

structure Squeezed (R : ℝ) (i j s : ℝ → Vec) : Prop where
  chart : ThirdResult p p.BG i j s R
  joined : ∀ᶠ q in pos0, Joint (Orders.C.totalAt p p.BG i j s q) (three p p.BG i j s q)
      (valC p p.BG i j s q)
  running : Tendsto (fun q => readThird p p.BG i j s q -
    ↑(q^(3/2:ℝ) * TeX.squeezedFinite p.α p.Λ p.c p.l p.m (mag (i q)) (mag (j q)) q))
      pos0 (𝓝 0)

structure Verified : Prop where
  orders : Orders.Verified D p g pot
  collapsed : ∀ X, General.Path D.k D.t X → FullA D p X
  single : ∀ X s, GeneralB.Path D X s → Single D p (GeneralB.frame X s)
  squeezed : ∀ R i j s, 0<R → ExchangeSqueezed.Moving R i j s → Squeezed p R i j s
  reduction : ∀ X s R i j u, GeneralB.Path D X s → 0<R → ExchangeSqueezed.Moving R i j u →
    PhysicalResult D p (GeneralB.frame X s) R i j u

theorem verify (hg : g 0 = -1) (ha : p.α≠0) (hl : 0<p.l) : Verified D p g pot := by
  have z := Orders.verify D p g pot hg ha hl
  have v := z.general
  refine ⟨z,fun _ x => physicalA v ha hl x,?_,?_,
    fun _ _ _ _ _ _ => BDOrderBC.physical v.paths ha hl⟩
  · intro X s m
    have b := fourth_result v.paths ha hl m
    refine ⟨b,linkB b ((z.singleSoft X s m).mono fun _ i => i.2.2.1),?_⟩
    intro K k
    apply ((v.single X s m).2.2.2 K k).congr'
    filter_upwards [b.retract] with q u
    unfold GeneralB.sum at u
    rw [ExchangeSingle.observable,u.limUnder_eq]
    rfl
  · intro R i j s hR c
    obtain ⟨_,_,e,bg,_⟩ := v.paths.built.tree.background
    obtain ⟨_,hp⟩ := External.produce p hl
    have b := third_result e hp ha hR c
    rw [bg] at b
    refine ⟨b,linkC b ((z.threePoint R i j s hR c).mono fun _ t => t.2.2.1),?_⟩
    apply (v.squeezed R i j s hR c).2.2.congr'
    filter_upwards [b.retract] with q d
    rw [ExchangeGradient.sumC,ExchangeGradient.oriented,d.limUnder_eq]
    rfl

theorem main (hg : g 0 = -1) (ha : p.α≠0) (hl : 0<p.l) :
    Verified D p g pot ∧
    (∀ n : ℝ, 0<n → Verified D (Central.scale p n) g pot) ∧
    (p.m < p.l → ∀ K, Central.route D K → ∀ j, Central.Leading D p K j) := by
  have t (n : ℝ) (hn : 0<n) : Verified D (Central.scale p n) g pot := by
    apply verify D _ g pot hg
    · simpa only [Central.scale,dite_eq_left hn] using ha
    · simpa only [Central.scale,dite_eq_left hn] using mul_pos hn hl
  exact ⟨verify D p g pot hg ha hl,t,fun h K k j =>
    Central.asymptotic D p ha h K j (fun n hn => (t n hn).orders.general.paths.built.tree.finite K k j)⟩
end MWZ.BoundaryAgreement
