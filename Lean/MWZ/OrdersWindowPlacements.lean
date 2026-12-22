module
public import MWZ.OrdersWindowJoin
public import MWZ.OrdersWindowE
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Windowed
open MWZ.Window MWZ.External MWZ.ExchangeBox MWZ.Attach MWZ.Spectrum Clock.Bulk.SK
variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave}
  {K : Mom} {r t i v : ℝ} {X : ℝ → Mom}
  (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0) (hv : (-v)^2=p.m^2)
include h hp ha hv

theorem arms (sh : Shape K r t i) (x : PhysicalPath X K) (hr : r<t+i) (ht : t<r+i)
    (hi : i<r+t) :
    (∃ A, Stable (integralB p (f 0) K (-v)) A) ∧
    (∃ A, Stable (integralC p (f 0) K (-v)) A) ∧
    (∃ A, Stable (integralE p (f 0) K (-v) r t i) A) := by
  have n := Attach.nz hv
  have y : v^2=p.m^2 := by simpa using hv
  let V := BD.Schlafli.vacuum sh.pu n
  let L := BD.Schlafli.vacuum sh.pr n
  let R := BD.Schlafli.vacuum sh.pt n
  have b := base hp ha false sh.pr sh.pt (hard1 sh) (by rw [sh.U];exact hr) hv
  have l := base hp ha true sh.pr sh.pt (hard1 sh) (by rw [sh.U];exact hr) hv
  have j := base hp ha true sh.pt sh.pr (hard1 sh) (by rw [sh.U];exact ht) hv
  have cl := pinched hp ha sh.pr sh.pt sh.pu hi sh.U V rfl hv
  have cr := pinched hp ha sh.pt sh.pr sh.pu (by linarith : i<t+r) sh.U V rfl hv
  have k := joined hp ha hv sh.pr sh.pt (hard1 sh) V L l cl
  have m := joined hp ha hv sh.pt sh.pr (hard1 sh) V R j cr
  refine ⟨⟨_,referenceB h hp ha sh hv b⟩,⟨_,Stable.congr (k.add m) ?_⟩,
    e_witness h hp ha hv sh x L rfl hr⟩
  intro w hw
  rw [Attach.integralC,Attach.partialC h hp ha y sh V rfl hw false L rfl,
    Attach.partialC h hp ha y sh V rfl hw true R rfl]
  rfl

open MWZ.ExchangeDirect in
theorem direct (k : Triplet K r t i) (hs : r+t+i=1) :
    ∃ A, Stable (placedD p (f 0) (cycle (cycle K)) (-v) r t i) A := by
  let H := ExchangeDirect.density p (f 0) (cycle (cycle K)) (-v)
  have a : Harmonic H := by
    intro e he
    have z (a : Bool) := (directB (r := r) (y := t) (z := i) hp ha hv a he).2.1 (-v)
    apply ((z false).add (z true)).congr
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    exact (density_eq h hp ha hv (on_cycle k) hx).symm
  let N := SK.Triangle.norm r t i
  have c : Harmonic (fun t => N * H t) := fun e he => by
    simpa only [IntegrableOn,mul_left_comm N] using! (a e he).const_mul N
  have b := (continuousOn_const (c:=N)).mul (density_cont h hp ha hv (on_cycle k))
  have y := (ExchangeDirect.abel h hp ha hv k hs)
  have z : Tendsto (fun e => ∫ x in Iio (0:ℝ), InIn.damping e (-x)*(N * H x)) pos0
      (𝓝 (Triad.factor p (-v) * Q (p.l+(-v)) r t i)) := by
    simpa only [mul_left_comm (InIn.damping _ _) N,integral_const_mul N,N,H,coefficient] using! y
  refine ⟨_, Stable.congr (strong b c (ExchangeSurface.ordinary b c z)) ?_⟩
  intro w _
  simp only [Pi.mul_apply,intervalIntegral.integral_const_mul];rfl

end MWZ.Orders.Windowed
