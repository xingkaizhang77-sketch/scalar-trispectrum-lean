module
public import MWZ.ExchangeSqueezedPath
public import MWZ.ExchangeBoxGeometry

/-! General three-leg paths. Only one hard modulus is fixed in the
limit. The other modulus and the relative angle follow from closure.
The three directions are allowed to move without converging. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.External MWZ.Spectrum
open MWZ.FiniteCollapsed MWZ.ExchangeBox MWZ.Triad

structure Moving (R : ℝ) (i j s : ℝ → Vec) : Prop where
  radial : ∀ k, 0<k → mag (s k) = k
  close : ∀ᶠ k in pos0, i k + j k + s k = 0
  scale : Tendsto (fun k => mag (i k)) pos0 (𝓝 R)

variable {R : ℝ} {r : Vec} {i j s : ℝ → Vec}

theorem drift (r : Vec) : Moving (mag r) (fun _ => -r) (fun k => r - ray k) ray := by
  refine ⟨fun _ h => radial h,.of_forall fun k => ?_,?_⟩
  · abel
  · simpa only [mag_flip] using (tendsto_const_nhds (x := mag (-r)) (f := pos0))

lemma Moving.gap (a : Moving R i j s) :
    ∀ᶠ k in pos0, |mag (i k) - mag (j k)| ≤ k := by
  filter_upwards [a.close,self_mem_nhdsWithin] with k c hk
  have z := soft_gap (i k) (j k)
  rwa [eq_neg_of_add_eq_zero_left c,mag_flip,a.radial k hk] at z

lemma Moving.swap (a : Moving R i j s) : Moving R j i s := by
  have z : Tendsto (fun k => mag (i k) - mag (j k)) pos0 (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun k : ℝ => k) pos0 (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa only [Real.norm_eq_abs] using a.gap
  refine ⟨a.radial,a.close.mono fun _ h => by rwa [add_comm (j _)],?_⟩
  simpa only [sub_sub_cancel,sub_zero] using a.scale.sub z

lemma Moving.dot (a : Moving R i j s) {u v : Vec} (hu : mag u = R) (hv : mag v = R)
    (hz : u+v=0) :
    Tendsto (fun k => (scalar (i k) (j k):ℂ)) pos0 (𝓝 (scalar u v:ℂ)) := by
  have c : Continuous (fun t : ℝ × ℝ × ℝ => Bulk.dot t.1 t.2.1 t.2.2) := by
    unfold Bulk.dot
    fun_prop
  have w : Tendsto (fun k : ℝ => k) pos0 (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have d := c.continuousAt.tendsto.comp (a.scale.prodMk_nhds (a.swap.scale.prodMk_nhds w))
  rw [Attach.dot_eq,hu,hv,hz,show mag (0:Vec) = 0 by simp [mag,scalar]]
  apply d.congr'
  filter_upwards [a.close,self_mem_nhdsWithin] with k z hk
  rw [Attach.dot_eq,eq_neg_of_add_eq_zero_left z,mag_flip,a.radial k hk]
  rfl

variable {u : Vec} (hu : 0<mag u)
  (h : Tendsto (fun k => mag (i k)) pos0 (𝓝 (mag u)))
include hu h

lemma radial_limit {F : Vec → ℂ} (c : ∀ z, 0<mag z → ContinuousAt F z)
    (m : ∀ x y, mag x = mag y → F x = F y) :
    Tendsto (fun k => F (i k)) pos0 (𝓝 (F u)) := by
  have r : Continuous ray := by
    apply continuous_pi
    intro a
    fin_cases a <;> simp [ray] <;> fun_prop
  have := radial hu
  rw [m u (ray (mag u)) this.symm]
  apply ((c _ (hu.trans_eq this.symm)).tendsto.comp (r.continuousAt.tendsto.comp h)).congr'
  filter_upwards [h.eventually (lt_mem_nhds hu)] with k hk
  exact m _ _ (radial hk)

lemma light_limit (b y : Bool) (t : ℝ) :
    Tendsto (fun k => Window.external (i k) b y t) pos0 (𝓝 (Window.external u b y t)) :=
  radial_limit hu h (fun _ hz => leg_move hz b y t)
    (fun _ _ e => by simp only [Window.external,e])

lemma massive_limit (p : Model) (a : Signs 2) (t : Times 2) (ht : Tilt.neg t) :
    Tendsto (fun k => Window.prop p (i k) a t 0 1) pos0 (𝓝 (Window.prop p u a t 0 1)) :=
  radial_limit hu h (fun _ hz => prop_move p hz a t ht 0 1)
    (fun _ _ e => by simp only [Window.prop,e])

end MWZ.ExchangeSqueezed
