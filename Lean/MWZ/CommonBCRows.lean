module
public import MWZ.CommonBCLayout
public import MWZ.CommonBCExtra
/-! All cyclic placements and both assignments of the squeezed pair.
Each row compares the time integral at the shared upper endpoint
with the already evaluated integral with separate upper endpoints. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.Attach (cycle)
variable {K : Mom} {q R : ℝ} {g : Action.Grad} {pot f U : Wave}
  {D : Central.Data} {X : ℝ → Mom} {s u i j : ℝ → Vec}

theorem prepare (hp : Physical p P) (ha : p.α≠0) (hk : 0<k) (ht : 0<t)
    {v : Vec} (hi : 0<mag v) (hs : k<t+mag v) (a : Bool) : Prepared p k t v a :=
  ⟨fun c => solve hp ha c a hk ht hi hs,fun d => ⟨extraInside hp ha hk ht hi hs a d,
    fun _ hx => extraGap hp ha hk ht hi hs a d hx,
    ⟨_,extraAdmits hp ha hk ht hi hs a d⟩,extraBound hp ha hk ht hi hs a d⟩⟩

theorem placed (h : EOM p g pot f U) (hp : Physical p P) (ha : p.α≠0)
    (l : BDOrderBC.OpenLegs K q) (hq : 0<q) :
    Placed p (f 0) K q :=
  ⟨fun o a => reached hp ha l (prepare hp ha (l.d o) (l.tpos o) l.m (l.ineq o) a) hq,
    fun a _ he => mixedE h hp ha l hq a he⟩

theorem currents (v : General.Inputs D p g pot) (ha : p.α≠0) (hl : 0<p.l)
    (m : GeneralB.Path D X s) :
    ∀ᶠ q in pos0, Placed p p.BG (GeneralB.frame X s q) q ∧
      Placed p p.BG (cycle (GeneralB.frame X s q)) q ∧
      Placed p p.BG (cycle (cycle (GeneralB.frame X s q))) q := by
  obtain ⟨f,U,h,bg,_⟩ := v.built.tree.background
  obtain ⟨P,hp⟩ := External.produce p hl
  rw [← bg]
  filter_upwards [BDOrderBC.opened m,self_mem_nhdsWithin] with q l hq
  exact ⟨placed h hp ha l.1 hq,placed h hp ha l.2.1 hq,placed h hp ha l.2.2 hq⟩

theorem mixed (h : EOM p g pot f U) (hp : Physical p P) (ha : p.α≠0)
    (hR : 0<R) (c : ExchangeSqueezed.Moving R i j u) :
    ∀ᶠ q in pos0, Bis p (f 0) i j u q ∧ Bis p (f 0) j i u q := by
  filter_upwards [self_mem_nhdsWithin,c.scale.eventually (lt_mem_nhds hR),
    c.swap.scale.eventually (lt_mem_nhds hR)] with q hq b d
  exact ⟨bis h hp ha c hq b d,bis h hp ha c.swap hq d b⟩

theorem rows (v : General.Inputs D p g pot) (ha : p.α≠0) (hl : 0<p.l)
    (m : GeneralB.Path D X s) (hR : 0<R) (c : ExchangeSqueezed.Moving R i j u) :
    Rows p (GeneralB.frame X s) i j u := by
  obtain ⟨f,U,h,bg,_⟩ := v.built.tree.background
  obtain ⟨P,hp⟩ := External.produce p hl
  refine ⟨currents v ha hl m,?_⟩
  rw [←bg]
  exact mixed h hp ha hR c

end MWZ.CommonBC
