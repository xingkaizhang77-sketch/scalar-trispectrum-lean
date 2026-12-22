module
public import MWZ.ExchangeSqueezedPathWholeJoin

/-! Iterated Abel removal for any converging hard lengths in
the nonderivative direct vertices of Appendices B and C. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeLate
open MWZ.Spectrum MWZ.ExchangeAbel
open MWZ.Window (Model)
open MWZ.External (Physical)

variable {p : Model} {P : Bool → Wave} {r y z : ℝ → ℝ} {R Y Z : ℝ}

lemma two_past (hp : Physical p P) (pr : Prepared p P) (a : Bool)
    (hr : 0<R) (hy : 0<Y) (dr : Tendsto r pos0 (𝓝 R)) (dy : Tendsto y pos0 (𝓝 Y)) :
    Early p P a (fun q => ExchangeDirect.two p a (r q) (y q))
      (predicted p (-MWZ.sign a * ExchangeArm.norm₂ R Y) (grad a R) (grad a Y) (grad a 0)) := by
  have hn := ((normMoves hr dr).mul (normMoves hy dy)).const_mul (-MWZ.sign a)
  have u := early hn hp pr a (show 0<R+Y+0 by linarith) dr dy tendsto_const_nhds
  have v (q : ℝ) : ExchangeDirect.two p a (r q) (y q) =
      expanded p.l (-MWZ.sign a * ExchangeArm.norm₂ (r q) (y q)) (grad a (r q))
        (grad a (y q)) (grad a 0) := funext (exact_two _ _ _ _)
  simp only [v]
  exact u

lemma three_past (hp : Physical p P) (pr : Prepared p P) (a : Bool)
    (hr : 0<R) (hy : 0<Y) (hz : 0<Z)
    (dr : Tendsto r pos0 (𝓝 R)) (dy : Tendsto y pos0 (𝓝 Y)) (dz : Tendsto z pos0 (𝓝 Z)) :
    Early p P a (fun q => ExchangeDirect.three p a (r q) (y q) (z q))
      (predicted p (-MWZ.sign a * ExchangeDirect.N R Y Z)
        (grad a R) (grad a Y) (grad a Z)) := by
  have hn := (((normMoves hr dr).mul (normMoves hy dy)).mul
    (normMoves hz dz)).const_mul (-MWZ.sign a)
  have u := early hn hp pr a (show 0<R+Y+Z by linarith) dr dy dz
  have v (q : ℝ) : ExchangeDirect.three p a (r q) (y q) (z q) =
      expanded p.l (-MWZ.sign a * ExchangeDirect.N (r q) (y q) (z q)) (grad a (r q))
        (grad a (y q)) (grad a (z q)) := funext (exact_three _ _ _ _ _)
  simp only [v]
  exact u

theorem two_whole (hp : Physical p P) (ha : p.α ≠ 0) (pr : Prepared p P)
    (a : Bool) (hr : 0<R) (hy : 0<Y) (dr : Tendsto r pos0 (𝓝 R))
    (dy : Tendsto y pos0 (𝓝 Y)) :
    Whole p P a (ExchangeDirect.two p a R Y)
      (fun q => ExchangeDirect.two p a (r q) (y q)) := by
  refine join hp ha (fun _ _ he => ExchangeDirect.directC hp ha rfl a he)
    (fun _ he => ExchangeDirect.directC hp ha rfl a he) ?_
    (testsT hr hy dr dy tendsto_const_nhds (.of_forall fun _ => le_rfl) p a)
    (testsT hr hy tendsto_const_nhds tendsto_const_nhds epsMoves epsSign p a)
    (testsT hr hy tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      (.of_forall fun _ => le_rfl) p a)
    (two_past hp pr a hr hy dr dy)
    (two_past hp pr a hr hy tendsto_const_nhds tendsto_const_nhds)
  filter_upwards [dr.eventually (lt_mem_nhds hr),dy.eventually (lt_mem_nhds hy)] with q x y₀
  exact testsT x y₀ tendsto_const_nhds tendsto_const_nhds epsMoves epsSign p a

theorem three_whole (hp : Physical p P) (ha : p.α ≠ 0) (pr : Prepared p P)
    (a : Bool) (hr : 0<R) (hy : 0<Y) (hz : 0<Z) (dr : Tendsto r pos0 (𝓝 R))
    (dy : Tendsto y pos0 (𝓝 Y)) (dz : Tendsto z pos0 (𝓝 Z)) :
    Whole p P a (ExchangeDirect.three p a R Y Z)
      (fun q => ExchangeDirect.three p a (r q) (y q) (z q)) := by
  refine join hp ha (fun _ _ he => ExchangeDirect.directB hp ha rfl a he)
    (fun _ he => ExchangeDirect.directB hp ha rfl a he) ?_
    (testsD hr hy hz dr dy dz tendsto_const_nhds (.of_forall fun _ => le_rfl) p a)
    (testsD hr hy hz tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds epsMoves epsSign p a)
    (testsD hr hy hz tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      (.of_forall fun _ => le_rfl) p a)
    (three_past hp pr a hr hy hz dr dy dz)
    (three_past hp pr a hr hy hz tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds)
  filter_upwards [dr.eventually (lt_mem_nhds hr),dy.eventually (lt_mem_nhds hy),
    dz.eventually (lt_mem_nhds hz)] with q x y₀ z₀
  exact testsD x y₀ z₀ tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds epsMoves epsSign p a

end MWZ.ExchangeLate
