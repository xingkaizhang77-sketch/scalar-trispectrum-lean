module
public import MWZ.QuarticGraph
/-! Extract signed complex coefficients from the graph, with its constant term determined as a limit. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}


open MWZ.FiniteCollapsed
def scan (p : Model) (z : ℂ) (i : ℝ → Vec) (j : Vec) (e B k : ℝ) :=
  graph p z (i k) j true e B

def residual (p : Model) (z : ℂ) (i : ℝ → Vec) (j : Vec) (e B k : ℝ) :=
  (scan p z i j e B k - limUnder pos0 (scan p z i j e B)) / R p k

def read (p : Model) (z : ℂ) (i : ℝ → Vec) (j : Vec) (v e B : ℝ) :=
  Triad.read v (residual p z i j e B)

variable {g : Action.Grad} {pot f u : Wave} (h : EOM p g pot f u)
    (hl : 0<p.l) {i : ℝ → Vec} {j : Vec} (hi : ∀ k:ℝ, 0<k → mag (i k)=k)
    (hj : mag j=1) (he : 0<e) (hb : B<0)

include h hl hi hj he hb
theorem physical_expansion :
    Tendsto (fun k => residual p (f 0) i j e B k -
      (tone p.m k * coeff p e B p.m + tone (-p.m) k * coeff p e B (-p.m))) pos0 (𝓝 0) := by
  obtain ⟨P,hp⟩ := External.produce p hl
  have m : Tendsto (scan p (f 0) i j e B) pos0 (𝓝 (background p e B)) := by
    apply (whole_zero hp he hb).congr'
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact (graph_eq h hp (hi k hk) hj hk hb).symm
  apply (expansion hp he hb).congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [center,residual,m.limUnder_eq,(whole_zero hp he hb).limUnder_eq,
    scan,graph_eq h hp (hi k hk) hj hk hb]

theorem probe {v : ℝ} (hv : v^2=p.m^2) :
    Tendsto (Triad.sample v (residual p (f 0) i j e B)) pos0 (𝓝 (coeff p e B v)) := by
  have y := physical_expansion h hl hi hj he hb
  apply Triad.identify (Moving.ne p hv) (B:=coeff p e B (-v))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with rfl | rfl
  · exact y
  · simp only [neg_neg,add_comm (tone (-p.m) _ * _)]
    exact y

theorem recovered {v : ℝ} (hv : v^2=p.m^2) :
    read p (f 0) i j v e B = coeff p e B v :=
  (probe h hl hi hj he hb hv).limUnder_eq
end MWZ.Quartic
