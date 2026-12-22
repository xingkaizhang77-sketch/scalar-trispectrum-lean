module
public import MWZ.TriadSum
/-! Evaluate the measured branch, keeping its complex phase. -/
open Complex Filter Clock Clock.Bulk Clock.InIn Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Triad
open MWZ.Window
variable {p : Model} {P : Bool → Wave} {j r t u : ℝ}
theorem result (hp : External.Physical p P) (ha : p.α ≠ 0) (hj : j ≠ 0)
    (hv : (-j)^2=p.m^2) (hr : 0<r) (ht : 0<t) (hu : 0<u)
    (hs : r+t+u=1) (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    Reads (measured p j r t u) (AppendixB.coef p.c p.l p.m j r t u) := by
  obtain ⟨hz,ht',hh,_⟩ := dictionary p.α p.l p.m (-j) ha hv
  have h : ReadsFour (AppendixB.graphs p.α p.c p.l p.m j r t u)
      (Paper.routed p.α p.c p.l p.m (-j) (Q (p.l-j) r t u) (abel (triangleLine p.l j r t u))) := by
    rw [AppendixB.graphs,dite_eq_left ⟨hr,ht,hu,hj⟩]
    exact read_triangle_integrals_finite hj hr ht hu hs ar at' au _ _ hh
  have k := (sum_read h).scale (Triad.factor p (-j))
  have actual := reads_window k (G := measured p j r t u)
    (fun w hw => sum_eq hp ha hv hw hr ht hu hj)
  convert actual using 1
  rw [AppendixB.coef,← soft_exact _ _ _ _ hz ht' hh,← diagrams_match p.α p.c _ _ _ ha hv]
  simp only [Triad.factor,Paper.routed,Bulk.sum,Bulk.route,Bulk.move,Bulk.current,Bulk.pinch,
    Bulk.charged,Bulk.split,Bulk.source,Bulk.cubic,div_eq_mul_inv]
  ring
end MWZ.Triad
