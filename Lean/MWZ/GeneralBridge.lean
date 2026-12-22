module
public import MWZ.GeneralComponents

/-! Identify the three path readings with the very same functions of
momentum used by Central.asymptotic. Rescale the single-soft coordinate
by the limiting hard sum, not by the running sum. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window MWZ.Window.Split MWZ.External MWZ.Spectrum MWZ.FiniteCollapsed
open MWZ.Moving (Block)


def setS (D : Central.Data) (q : ℝ) : Central.Data :=
  if h : 0<q then {D with s:=q, hs:=h} else D

def setR (D : Central.Data) (q : ℝ) : Central.Data :=
  if h : 0<q then {D with r:=q, hr:=h} else D

variable (D : Central.Data) (p : Model) (g : Action.Grad) (pot : Wave)

structure Inputs : Prop where
  built : Exchange.Verified D p g pot
  anyCollapsed : ∀ X, Path D.k D.t X → Result p D.k D.t X
  A : ∀ X, Path D.k D.t X → ∀ n, Tendsto
    (fun q => read p (X q) q - Central.A (setS D q) p n) pos0 (𝓝 0)
  B : ∀ K X, Central.route D K → ExchangeBox.PhysicalPath X K → Tendsto
    (fun q => ExchangeSingle.observable D p p.BG X q -
      q^(3/2:ℝ) * (Central.B (setR D (ExchangeSingle.total D*q)) p K).re) pos0 (𝓝 0)
  C : ∀ i j s, ExchangeSqueezed.Moving D.k i j s → Tendsto
    (fun q => ExchangeGradient.sumC p p.BG i j s (ExchangeSqueezed.integratedU p p.BG i j s) q -
      ↑(q^(3/2:ℝ)) * Central.C D p q) pos0 (𝓝 0)

theorem bridge (hg : g 0 = -1) (ha : p.α≠0) (hl : 0<p.l) : Inputs D p g pot := by
  have e (E : Central.Data) := Exchange.verify E p g pot hg ha hl
  have t := e D
  obtain ⟨f,v,h,bg,_⟩ := t.tree.background
  obtain ⟨P,hp⟩ := External.produce p hl
  have a {X : ℝ → Mom} := result (X:=X) h bg hp ha D.hk D.ht t.collapsedEnds
  refine ⟨t,fun _ y => a y,?_,?_,?_⟩
  · intro X x n
    apply ((a x).unsampled n).congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp only [Central.A,setS,dite_eq_left (mem_Ioi.mp hq),Central.shape]
  · intro K X k path
    apply (t.singleRead K X k path).soft.congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    have pos : 0<ExchangeSingle.total D*q :=
      mul_pos (add_pos (add_pos D.hx D.hy) D.hz) (mem_Ioi.mp hq)
    let T := setR D (ExchangeSingle.total D*q)
    have k' : Central.route T K := by simpa only [T,setR,dite_eq_left pos,Central.route] using k
    rw [((e T).tree.finite K k' 0).2.1,ofReal_re]
    simp only [Central.EqB,T,setR,dite_eq_left pos,ExchangeSingle.target]
  · intro i j s c
    obtain ⟨K,k⟩ := Central.geometry D
    apply (t.squeezedRead _ i j s D.hk c).2.congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [(t.tree.finite K k 0).2.2 q hq,ofReal_mul]
    rfl

end MWZ.General
