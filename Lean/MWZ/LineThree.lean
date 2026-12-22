module
public import MWZ.LineBlock
/-! All three direct tags and both placements of both hard mixings.
The local particular solution is subtracted before any hard integrations. -/
open Complex Filter Set Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.External
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.FiniteCollapsed MWZ.Spectrum MWZ.Moving

def measuredTag (p : Model) (P : Bool → Wave) (i j : Vec) (e x k : ℝ) : Tag → ℂ
  | .inl a => arm p P (Split.direct p i j true a) 0 e x k
  | .inr (false,y) => arm p P (Split.mixed p i j true y) 0 e x k
  | .inr (true,y) => arm p P (Split.mixed p j i true y) 0 e x k

def oriented (p : Model) (P : Bool → Wave) (i j : Vec) (e x k : ℝ) :=
  ∑ z, measuredTag p P i j e x k z

variable {p : Model} {P : Bool → Wave} (hp : Physical p P)
  {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j)
  {e x : ℝ} (he : 0<e) (hx : 0<x)

include hp hi hj he hx in
lemma soft_tag (z : Tag) :
    Tendsto (fun k => measuredTag p P i j e x k z -
      ∑ b : Bool, channel p k (index p.m b) * rightEnd p i j true (index p.m b) z e x) pos0 (𝓝 0) := by
  rcases z with a|⟨_|_,y⟩
  · exact soft_arm hp 0 (fun w => direct_reg w p i j true a) (direct_growth p hj hi true a) he hx
  · exact soft_arm hp 0 (fun w => mix_reg w p i j hj true y) (mixed_growth p hj hi true y) he hx
  · exact soft_arm hp 0 (fun w => mix_reg w p j i hi true y) (mixed_growth p hi hj true y) he hx

include hp hi hj he hx in
lemma soft_sum :
    Tendsto (fun k => oriented p P i j e x k -
      ∑ b : Bool, channel p k (index p.m b) * right p i j true (index p.m b) e x) pos0 (𝓝 0) := by
  have t := tendsto_finsetSum Finset.univ fun z _ => soft_tag hp hi hj he hx z
  simp only [Finset.sum_const_zero,Finset.sum_sub_distrib] at t
  simp only [oriented,Spectrum.right,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Tag)) (t := (Finset.univ : Finset Bool))] at t
  exact t

abbrev sequential := (pos0.curry pos0).curry pos0
lemma amp_unit (l : ℝ) {k : ℝ} (hk : 0<k) : ‖(k:ℂ)^ix l‖ = 1 := by
  rw [norm_cpow_eq_rpow_re_of_pos hk]
  simp [ix]

include hp hi hj in
theorem oriented_limit (eq : mag i = mag j) (hz : i+j=0) :
    Tendsto (fun t => oriented p P i j t.1.1 t.1.2 t.2 -
      ∑ b : Bool, channel p t.2 (index p.m b) * sumAt (index p.m b) (out p j true)) sequential (𝓝 0) := by
  have g : Tendsto (fun t => oriented p P i j t.1.1 t.1.2 t.2 -
      ∑ b : Bool, channel p t.2 (index p.m b) * right p i j true (index p.m b) t.1.1 t.1.2)
      sequential (𝓝 0) := by
    apply cascade (g := fun _ => 0) tendsto_const_nhds
    rw [eventually_curry_iff]
    filter_upwards [self_mem_nhdsWithin] with e he
    filter_upwards [self_mem_nhdsWithin] with x hx using soft_sum hp hi hj he hx
  have z (b : Bool) : Tendsto (fun t => channel p t.2 (index p.m b) *
      right p i j true (index p.m b) t.1.1 t.1.2 - channel p t.2 (index p.m b) *
      sumAt (index p.m b) (out p j true)) sequential (𝓝 0) := by
    have a : Tendsto (fun t => t.1) sequential (pos0.curry pos0) := tendsto_fst.mono_left curry_le_prod
    have d : Tendsto (fun t => t.2) sequential pos0 := tendsto_snd.mono_left curry_le_prod
    have u := (((iterated (Spectrum.evaluate p hi hj true eq hz b)).comp a).sub_const
      (sumAt (index p.m b) (out p j true))).norm.const_mul ‖pref p * p.c * BD.g p.l p.m (index p.m b)‖
    rw [sub_self,norm_zero,mul_zero] at u
    apply squeeze_zero_norm' _ u
    filter_upwards [d.eventually self_mem_nhdsWithin] with t ht
    rw [← mul_sub,norm_mul,channel,norm_mul,amp_unit _ ht,mul_one]
    exact le_rfl
  simpa only [Finset.sum_const_zero,Finset.sum_sub_distrib,zero_add,sub_add_sub_cancel] using
    g.add (tendsto_finsetSum Finset.univ fun b _ => z b)
end MWZ.External
