module
public import MWZ.JetWindow
/-! No boundary data, subtraction scale or averaging parameter in the
integral input. The surviving edge is derived by comparison. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Surface
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
variable (p : Model) {i j : Vec} (hj : 0 < mag j) (q b : Bool) {v a t : ℝ}

def bare (i j : Vec) (q : Bool) (t : ℝ) : Block :=
  fun b v => Branch.directValue p j q b v t + Branch.sum4 p i j q b v t

include hj in
theorem limit (eq : mag i = mag j) (hz : i+j=0) (hl : 0<p.l) (u : Bool) :
    Tendsto (fun t => bare p i j q t b (index p.m u)) atTop
      (𝓝 ((out p j q - Flux.residue p (mag j) q) b (index p.m u))) := by
  have r := read p hj q b eq hl u
  have c := Branch.close_limit r
  obtain ⟨A,g,h,k⟩ := ((Branch.recover p hj eq hz q b u).and
    (Branch.tail_int (Branch.close_meas r) c)).exists
  apply (g.sub (Branch.mean_limit c h k)).congr
  intro t
  exact add_sub_cancel_right _ _

include hj in
theorem check_edge (eq : mag i = mag j) (hz : i+j=0) (hl : 0<p.l)
    (ha : p.α≠0) (hc : p.c≠0) (hn : p.c≠1) (u : Bool) :
    ¬ Tendsto (fun t => bare p i j q t b (index p.m u)) atTop
      (𝓝 (out p j q b (index p.m u))) := by
  intro h
  have e := tendsto_nhds_unique (limit p hj q b eq hz hl u) h
  simp only [Pi.sub_apply,sub_eq_self] at e
  exact Flux.nonzero p q b hj hl ha hc hn (Flux.index_sq u p) e
end MWZ.Surface
