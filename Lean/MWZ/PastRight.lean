module
public import MWZ.PastEnd
/-! Removing the polynomial prefactor in the early regulator for the
actual sum of seven diagrams. The unweighted moment remains complex. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Past
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving
variable (p : Model) {k l : Vec} (hk : 0<mag k) (hl : 0<mag l) (q u : Bool)

def moment (k l : Vec) (f : ℝ → ℝ → ℂ) (e : ℝ) :=
  Tilt.sumEnd p q k l (fun _ => endAt f e (index p.m (!u)))

include hk hl in
theorem comparison (z : Order.Tag) :
    Compares (rightEnd p k l (!q) (index p.m (!u)) z)
      (fun e => moment p q u k l simple e z) (fun e => moment p q u k l damping e z) := by
  obtain ⟨R⟩ := available p
  let d := min (mag k) (mag l)
  let D := max (mag k) (mag l)
  have hd : 0<d := lt_min hk hl
  have hD : 0<D := hk.trans_le (le_max_left _ _)
  have i : Band d D k := ⟨min_le_left _ _,le_max_left _ _⟩
  have j : Band d D l := ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨c,b⟩ := Tilt.arm_degrees R d D
  let v := index p.m (!u)
  rcases z with y|⟨_|_,y⟩
  · exact compareEnd (fun w => direct_reg w p k l (!q) y)
      (direct_growth p hl hk (!q) y) c (fun _ => Tilt.single R hd hD i j (!q) v y)
  · exact compareEnd (fun w => mix_reg w p k l hl (!q) y)
      (mixed_growth p hl hk (!q) y) b (fun _ => Tilt.double R hd hD i j (!q) v y)
  · exact compareEnd (fun w => mix_reg w p l k hk (!q) y)
      (mixed_growth p hk hl (!q) y) b (fun _ => Tilt.double R hd hD j i (!q) v y)

def plain (k l : Vec) (e : ℝ) := ∑ z, moment p q u k l simple e z

include hk hl in
theorem read (eq : mag k = mag l) (hz : k+l=0) :
    Tendsto (plain p q u k l) pos0 (𝓝 (sumAt (index p.m (!u)) (out p l (!q)))) := by
  have a := comparison p hk hl q u
  apply unweight (G := fun e => ∑ z, moment p q u k l damping e z)
  · intro t ht
    simp only [plain,Finset.mul_sum]
    exact HasDerivAt.fun_sum (fun z _ => (a z).2 t ht)
  · obtain ⟨L,h,v⟩ := Spectrum.evaluate p hk hl (!q) eq hz (!u)
    apply v.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    exact tendsto_nhds_unique (h e he) (tendsto_finsetSum _ (fun z _ => (a z).1 e he))

variable (K : Mom) (h2 : 0<mag (K 2)) (h3 : 0<mag (K 3))

def coefficient (e : ℝ) :=
  deltaWeight p.m 1 u u * Flux.residue p (mag (K 1)) q true (index p.m u) *
    plain p q u (K 2) (K 3) e

include h2 h3 in
theorem remove (eq : mag (K 2) = mag (K 3)) (hz : K 2 + K 3 = 0) :
    Tendsto (coefficient p q u K) pos0 (𝓝 (finalCoeff p K q u)) := by
  rw [finalCoeff,Flux.weights u _ _ (Flux.neg p q _)]
  exact (read p h2 h3 q u eq hz).const_mul _
end MWZ.Past
