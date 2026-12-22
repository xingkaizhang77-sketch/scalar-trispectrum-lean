module
public import MWZ.ExchangeSqueezedPathSum

/-! A conserving triangular path with no equality assumption on the
two hard lengths. At each k the local source is evaluated at the actual
hard momenta. This removes its drift before the k^(3/2) rescaling. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.External MWZ.Spectrum

def reconstructed (p : Model) (B : ℂ) (i j s : ℝ → Vec) (e x k : ℝ) :=
  (actual p B i j s e x k - baseline p (i k) (j k) e x) / (↑(k^(3/2:ℝ)):ℂ)

variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f w : Wave}
    {R e x : ℝ} {i j s : ℝ → Vec} {u v : Vec}
    (h : EOM p g pot f w) (hp : Physical p P) (he : 0<e) (hx : 0<x)
    (hR : 0<R) (c : Moving R i j s) (hu : mag u=R) (hv : mag v=R) (hz : u+v=0)

include h hp he hx hR c
theorem same_read :
    ∀ᶠ k in pos0, reconstructed p (f 0) i j s e x k =
      Selection.extracted p (f 0) (i k) (j k) s e x k := by
  filter_upwards [c.scale.eventually (lt_mem_nhds hR),c.swap.scale.eventually (lt_mem_nhds hR)]
    with k hi hj
  rw [reconstructed,actual,Selection.extracted,Selection.cube_eq,
    (leading h hp hi hj c.radial he hx).limUnder_eq]

include hu hv hz
theorem moving_error :
    Tendsto (fun k => reconstructed p (f 0) i j s e x k -
      Selection.extracted p (f 0) u v s e x k) pos0 (𝓝 0) := by
  have z := (stable_arms hp he hx hR c hu hv hz).1
  have a := z.add (continuous_conj.continuousAt.tendsto.comp z)
  rw [map_zero,add_zero] at a
  apply a.congr'
  filter_upwards [c.scale.eventually (lt_mem_nhds hR),c.swap.scale.eventually (lt_mem_nhds hR),
    same_read h hp he hx hR c,self_mem_nhdsWithin] with k hi hj hm hk
  rw [hm,Selection.extracted_eq,External.extract h hp hi hj c.radial he hx hk,
    External.extract h hp (hR.trans_eq hu.symm) (hR.trans_eq hv.symm) c.radial he hx hk]
  simp only [Function.comp_apply,map_sub]
  abel

theorem moving_baseline : Tendsto (actual p (f 0) i j s e x) pos0
    (𝓝 (baseline p u v e x)) := by
  have hi := hR.trans_eq hu.symm
  have hj := hR.trans_eq hv.symm
  have z := moving_error h hp he hx hR c hu hv hz
  have y := (vanish_power.mul z).add ((leading h hp hi hj c.radial he hx).sub_const
    (baseline p u v e x))
  have d := y.add (stable_arms hp he hx hR c hu hv hz).2
  rw [zero_mul,sub_self,zero_add,zero_add] at d
  apply d.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have m := ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (show 0<k from hk) (3/2:ℝ)).ne'
  rw [reconstructed,Selection.extracted_eq,External.extracted,
    (leading h hp hi hj c.radial he hx).limUnder_eq,mul_sub,
    mul_div_cancel₀ _ m,mul_div_cancel₀ _ m]
  abel

end MWZ.ExchangeSqueezed
