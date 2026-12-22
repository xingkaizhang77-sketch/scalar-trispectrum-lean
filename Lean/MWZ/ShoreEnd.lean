module
public import MWZ.TiePaper
public import MWZ.InnerPaper
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The current insertion has a limit at fixed physical time, before separating hard scales. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge

structure Ready (V : ℝ → Wave) : Prop extends Tie.Small V where
  closes : ∀ c : ℝ, c<0 → Inner.has (fun b => V b c)
  near : ∀ c : ℝ, c<0 → Tendsto (fun x : ℝ × ℝ => V (x.1*x.2) (x.1*c)) Wedge.joint (𝓝 0)

variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a : Bool) (v : ℝ)

include hl eq in
theorem direct (hv : v≠0) : Ready (residue3 p q a v k l) := by
  refine ⟨residue_small p hl eq q a v hv,?_,?_⟩
  · intro c hc
    have r := ((Inner.direct p (j:=l) q a hv hc).scale (plainCoef p)).add
      ((Inner.grad p (i:=k) (j:=l) q a hv hc).scale (gradCoef p q))
    apply ((r.scale I).scale (MWZ.sign a)).same
    filter_upwards [Ioo_mem_nhdsLT hc] with b hb
    exact (residue_eq p hl eq q a v hb.2 hb.1.le).symm
  intro c hc
  apply ((small3 p q a v k l hv).comp
    (((Mean.towards hc).comp Wedge.ht).prodMk Wedge.both)).congr'
  filter_upwards [Wedge.start,Wedge.bt.eventually (Ioo_mem_nhdsLT hc)] with x hx ht
  exact (residue_eq p hl eq q a v (mul_neg_of_pos_of_neg hx.1 hx.2)
    (mul_le_mul_of_nonneg_left ht.1.le hx.1.le)).symm

include hl eq in
theorem fixed_end (c : ℝ) :
    Tendsto (fun b => OpenEnd.edge (b:=b) p hl eq q y a v true c) future
      (𝓝 (OpenEnd.edge (b:=0) p hl eq q y a v true c)) := by
  have t : Path (future ×ˢ pos0) Prod.snd Prod.fst 0 :=
    OpenEnd.joint tendsto_snd (tendsto_fst.mono_right nhdsWithin_le_nhds)
  have j := (piece_limit p hl eq q y a v t true).limit c
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have u := Metric.tendsto_nhds.mp j (ε/2) (half_pos he)
  filter_upwards [u.curry,Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with b h hb
  have m := (piece_limit p hl eq q y a v (OpenEnd.fixed hb.1.le) true).limit c
  exact lt_of_le_of_lt (le_of_tendsto (m.dist tendsto_const_nhds) (h.mono fun _ hy => hy.le))
    (by linarith)
end MWZ.Shore
