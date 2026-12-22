module
public import MWZ.ReturnProjection
/-! The angular tails can therefore be removed along a common path with an arbitrary late cutoff. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}


variable (p : Model) (a : Bool) (hj : 0<mag j) {v : ℝ} (hv : v^2=p.m^2)
lemma light_limit (a : Bool) (hj : 0<mag j) :
    Tendsto (fun t => LogPlane.lamp a j false (LogPlane.edge t)) future
      (𝓝 (extNorm (mag j))) := by
  have c : Continuous (Dyson.leg (mag j) a).f := by
    simp only [Dyson.leg,Bulk.external,Bulk.light,Bulk.plane]
    fun_prop
  have z := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Iio 0))
  rw [show (Dyson.leg (mag j) a).f 0 = extNorm (mag j) by
    simp [Dyson.leg,Bulk.external,Bulk.light,Bulk.plane]] at z
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (K_real a hj (mem_Iio.mp ht)).1.symm

include hj hv
theorem negligible {ι : Type} {l : Filter ι} {b : ι → ℝ} {X : ι → Data}
    (ht : Tendsto b l future) (hx : Tendsto X l (𝓝 0)) :
    Tendsto (fun i => slope p j a v (b i) (X i)) l (𝓝 0) := by
  have t (b u : Bool) : Tendsto (fun i => X i b u) l (𝓝 0) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hx b) u
  have P := (positive p hj hv).comp ht
  have N := (negative p hj hv).comp ht
  have r (u : Bool) := (P.mul (t true u)).add (N.mul (t false u))
  have z := ((((light_limit a hj).comp ht).mul ((r false).add (r true))).const_mul
      (2*I*(p.Λ:ℂ))).const_mul (Fields.scaleF p a) |>.neg
  simp only [mul_zero,zero_add,neg_zero] at z
  apply z.congr'
  filter_upwards with i
  simp only [Function.comp_apply,projected,slope,LinearMap.coe_mk,AddHom.coe_mk,Switching.combine]
  ring

theorem diagonal {ι : Type} {l : Filter ι} {b : ι → ℝ} {X : ι → Data}
    (hl : 0<p.l) (h : Allowed θ θ) (w : Cutoffs)
    (ht : Tendsto b l future)
    (hx : Tendsto X l (𝓝 (anchor p j w.b - full p j w θ))) :
    Tendsto (fun i => row p j a v (b i) (X i)) l (𝓝 (Fields.extra p (mag j) a v)) := by
  have r := hx.sub_const (anchor p j w.b - full p j w θ)
  rw [sub_self] at r
  have d := ((finite p a w h hj hv hl).comp ht).add (negligible p a hj hv ht r)
  rw [add_zero] at d
  apply d.congr'
  filter_upwards with i
  simp only [Function.comp_apply,map_sub]
  rw [←affine p j a v (b i) (X i),← affine p j a v (b i) (anchor p j w.b - full p j w θ)]
  rw [map_sub]
  abel
end MWZ.Return
