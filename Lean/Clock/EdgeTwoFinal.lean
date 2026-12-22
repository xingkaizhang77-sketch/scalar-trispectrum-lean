module
public import Clock.EdgeTwo
public import Clock.BDModeTall
/-! The complete quadratic adjoint surface, including the long-time Abel tail. -/
open Complex
@[expose] public noncomputable section
namespace Clock.Bulk.SK

theorem read_edge₂ (l p q : ℝ) {r m : ℝ} (V : Vacuum r m) (hm : m ≠ 0) (hx : r < p+q) :
    Reads (fun c => extract l p q V.kernel c Sample.edge₂) 0 :=
  read_edge₂_of_tail l p q V hm (Initial.endpoint_tail l p q V hm hx)

end Clock.Bulk.SK
