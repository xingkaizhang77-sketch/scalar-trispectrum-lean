module
public import MWZ.SyncedPastA
public import MWZ.SyncedPastBC
/-! Common initial scale on both tilted BD branches. For every allowed
momentum path we remove T first, then θ, then the common negative b.
The leading signal is compared with the printed expressions only after
these limits. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.SyncedPast
open MWZ.Window MWZ.Spectrum MWZ.External MWZ.ExchangeCharged MWZ.BDOrderBC MWZ.LogPlane
variable {a : Bool} {F G : Hol} {r s b : ℝ}
set_option maxHeartbeats 900000

open MWZ.CommonOuter MWZ.CommonTransport MWZ.BoundaryAgreement
open MWZ.GeneralB (frame)
open MWZ.ExchangeSingle (total)
open MWZ.ExchangeSqueezed (Moving)

def read (X : Orders.Field) : ℂ :=
  limUnder future fun b => limUnder pos0 fun θ => limUnder atBot fun T => X θ (T,b)

theorem reading {X : Orders.Field} {v : ℂ} (h : physical X v) : read X = v := by
  obtain ⟨A,t,u⟩ := h
  apply Tendsto.limUnder_eq
  apply t.congr'
  filter_upwards [u] with b m
  obtain ⟨B,i,r⟩ := m
  symm
  apply Tendsto.limUnder_eq
  apply i.congr'
  filter_upwards [r] with θ y using y.limUnder_eq.symm

structure Pass (X Y : Orders.Field) (v : ℂ) : Prop where
  fixed : ∀ᶠ b in future, Same b X Y
  limits : physical X v
  equal : read X = CommonEnd.observe Y

lemma pass {X Y L : Orders.Field} {v : ℂ} (h : CommonEnd.Margin L Y v)
    (k : ∀ᶠ b in future, Same b X Y) : Pass X Y v :=
  ⟨k,transfer h.physical k,(reading (transfer h.physical k)).trans h.time.val.limUnder_eq.symm⟩

def signalB (D : Central.Data) (p : Model) (Z : ℝ → Mom) (q : ℝ) :=
  ExchangeSingle.prefactor D p * (tone p.l q * read (fourth D p (Z q) q)).re

def signalC (p : Model) (i j s : ℝ → Vec) (q : ℝ) :=
  let V := tone p.l q * (ExchangeGradient.amplitude p * read (squeezed p i j s q))
  V + conj V

variable (D : Central.Data) (p : Model) (g : Action.Grad) (pot : Wave)

structure Predictions : Prop where
  old : CommonEnd.Predictions D p g pot
  a : ∀ X, General.Path D.k D.t X →
    (∀ᶠ q in pos0, Pass (collapsed p (X q) q) (CommonA.pure p (X q) q)
      (General.read p (X q) q)) ∧
    Tendsto (fun q => read (collapsed p (X q) q) -
      (TeX.collapsedFinite p.α p.Λ p.c p.l p.m D.k D.k D.t D.t q : ℂ)) pos0 (𝓝 0)
  b : ∀ X s, GeneralB.Path D X s →
    (∀ᶠ q in pos0, let Z := frame X s; Pass (fourth D p (Z q) q) (rayFourth D p (Z q) q)
      (valB D p Z q - offsetB D p Z q)) ∧
    Tendsto (fun q => signalB D p (frame X s) q - q^(3/2:ℝ) *
      TeX.singleFinite p.α p.Λ p.c p.l p.m D.x D.y D.z (total D*q)) pos0 (𝓝 0)
  c : ∀ R i j s, 0<R → Moving R i j s →
    (∀ᶠ q in pos0, Pass (squeezed p i j s q) (rayC p i j s q)
      (valC p p.BG i j s q - offsetC p i j q)) ∧
    Tendsto (fun q => signalC p i j s q -
      ↑(q^(3/2:ℝ) * TeX.squeezedFinite p.α p.Λ p.c p.l p.m (mag (i q)) (mag (j q)) q))
      pos0 (𝓝 0)

theorem predictions (hg : g 0 = -1) (ha : p.α≠0) (hl : 0<p.l) : Predictions D p g pot := by
  have v := CommonEnd.predictions D p g pot hg ha hl
  obtain ⟨_,hp⟩ := External.produce p hl
  obtain ⟨_,_,h,_,_⟩ := v.all.surfaces.layered.orders.general.paths.built.tree.background
  refine ⟨v,?_,?_,?_⟩
  · intro X x
    obtain ⟨_,_,hd,_,cfg⟩ := x.band D.hk D.ht
    have l : ∀ᶠ q in pos0, Pass (collapsed p (X q) q) (CommonA.pure p (X q) q)
        (General.read p (X q) q) := by
      filter_upwards [(v.a X x).1,(v.all.surfaces.collapsed X x).original.ends,cfg] with q m f y
      apply pass m
      filter_upwards [Ioo_mem_nhdsLT neg_one_lt_zero] with b hb using collapsed_same hd y f hb
    refine ⟨l,(v.a X x).2.congr' ?_⟩
    filter_upwards [l] with q u
    rw [u.equal]; rfl
  · intro X s m
    let Z := frame X s
    have l : ∀ᶠ q in pos0, Pass (fourth D p (Z q) q) (rayFourth D p (Z q) q)
        (valB D p Z q - offsetB D p Z q) := by
      filter_upwards [(v.b X s m).1,opened m,self_mem_nhdsWithin] with q j t hq
      apply pass j
      filter_upwards [self_mem_nhdsWithin] with b hb using single_same h hp ha hq t.1 t.2.1 t.2.2 _ _ _ hb
    refine ⟨l,(v.b X s m).2.congr' ?_⟩
    filter_upwards [l] with q u
    unfold signalB CommonEnd.singleBD
    simp only [Z] at u
    rw [u.equal]
  · intro R i j s hr c
    have l : ∀ᶠ q in pos0, Pass (squeezed p i j s q) (rayC p i j s q)
        (valC p p.BG i j s q - offsetC p i j q) := by
      filter_upwards [(v.c R i j s hr c).1,self_mem_nhdsWithin,
        c.scale.eventually (lt_mem_nhds hr),c.swap.scale.eventually (lt_mem_nhds hr)] with q m hq hi hj
      apply pass m
      filter_upwards [self_mem_nhdsWithin] with b hb using squeezed_same h hp ha c hq hi hj hb
    refine ⟨l,(v.c R i j s hr c).2.congr' ?_⟩
    filter_upwards [l] with q u
    unfold signalC CommonEnd.thirdBD
    rw [u.equal]

theorem results (hg : g 0 = -1) (ha : p.α≠0) (hl : 0<p.l) :
    Predictions D p g pot ∧
    (∀ n : ℝ, 0<n → Predictions D (Central.scale p n) g pot) ∧
    (p.m < p.l → ∀ K, Central.route D K → ∀ j, Central.Leading D p K j) := by
  have t (n : ℝ) (hn : 0<n) : Predictions D (Central.scale p n) g pot := by
    apply predictions D _ g pot hg
    · simpa only [Central.scale,dite_eq_left hn] using ha
    · simpa only [Central.scale,dite_eq_left hn] using mul_pos hn hl
  exact ⟨predictions D p g pot hg ha hl,t,fun h K k j =>
    Central.asymptotic D p ha h K j (fun n hn =>
      (t n hn).old.all.surfaces.layered.orders.general.paths.built.tree.finite K k j)⟩

end MWZ.SyncedPast
