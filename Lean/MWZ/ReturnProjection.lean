module
public import MWZ.ReturnFinite
/-! Bound the two independent terminal projection factors as the final surface approaches zero. Both powers of the Hankel function are included. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}


variable (p : Model) (a : Bool) (hj : 0<mag j) {v : ℝ} (hv : v^2=p.m^2)

def projected (p : Model) (j : Vec) (b : Bool) (v t : ℝ) :=
  Switching.factor 0 v (LogPlane.edge t) * Switching.projection p j v t b

include hj hv
theorem positive :
    Tendsto (projected p j true v) future (𝓝 (Flux.coef (mag j) v)) := by
  have hm : p.m≠0 := (Action.mu_pos p.principal).ne'
  apply (Flux.mode_limit hj hm hv).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have n := mem_Iio.mp ht
  rw [projected,factor_real _ _ n,projection]
  simp only [Ray.bad,ite_true,pos_slope hj hm]
  rw [LogPlane.pos]
  unfold LogPlane.edge
  rw [continue_real (BD.Schlafli.free hj hm)]
  simp only [dataAt,edge_time n,ofReal_zero,zero_mul,exp_zero,one_mul]
  rfl

theorem negative :
    Tendsto (projected p j false v) future
      (𝓝 (-I * (I * conj (Flux.coef (mag j) (-v))))) := by
  have hm : p.m≠0 := (Action.mu_pos p.principal).ne'
  apply ((Flux.dual hj hm hv).const_mul (-I)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have n := mem_Iio.mp ht
  rw [projected,factor_real _ _ n,projection]
  simp only [Ray.bad,Bool.false_eq_true,ite_false,neg_slope hj hm]
  let H := BD.Schlafli.vacuum hj hm
  rw [show LogPlane.neg (mag j) p.m (LogPlane.edge t) =
    -I*(continueMode (mag j) p.m H.v H.dv (LogPlane.edge t)).1 from rfl]
  unfold H LogPlane.edge
  rw [continue_real (BD.Schlafli.vacuum hj hm).negative]
  simp only [dataAt,edge_time n,ofReal_zero,zero_mul,exp_zero,one_mul,Flux.core]
  ring
end MWZ.Return
