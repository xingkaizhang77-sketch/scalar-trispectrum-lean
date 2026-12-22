module
public import MWZ.BDOrderABlock

/-! The nested response continued to a complex outer vertex is exactly the
limit of ordered BD inner integrations. Both placements and both charge
orientations are included, with a common real closing surface inside. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA.Native
open MWZ.LogPlane MWZ.Window MWZ.BDOrderBC MWZ.Spectrum
open SoftRetarded (endFilter)
set_option maxHeartbeats 550000
variable {p : Model} {i j : Vec} {P : Bool → Wave}

def innerBD (p : Model) (j : Vec) (q a : Bool) (θ : ℝ) (w : Cutoffs) (z : ℂ) :=
  let J := fun b u => External.pref p *
    BDOrderBC.ordered p (mag j) b (BDOrderBC.soft p (mag j)) θ w.a w.b u
  if q then conj (J (!a) (conj z)) else J a z

theorem inner_limit (hp : External.Physical p P) (ha : p.α ≠ 0)
    (hj : 0<mag j) (q a : Bool) :
    ∀ᶠ θ in pos0, ∀ z, Tendsto (fun w => innerBD p j q a θ w z) endFilter
      (𝓝 (extend (lineFn p j q a) z)) := by
  have := SoftRetarded.path_limit.neBot
  cases q
  · obtain ⟨B,f,_,h⟩ := (soft_solved hp ha hj a).solution
    rw [identify (W:=lineFn p j false a) f.grade.diff
      (fun t ht => (f.real t ht).trans (hp.actual j hj a t ht).limUnder_eq.symm)]
    filter_upwards [h] with θ d
    exact fun z => (d z).const_mul (External.pref p)
  · obtain ⟨B,f,_,h⟩ := (soft_solved hp ha hj (!a)).solution
    let F := fun z => External.pref p *
      BDOrderBC.green p (mag j) (!a) (BDOrderBC.soft p (mag j)) B z
    have k : Differentiable ℂ (fun z => conj (F (conj z))) := by
      intro z
      simpa [F,Function.comp_def] using (f.grade.diff (conj z)).conj_conj
    rw [identify (W:=lineFn p j true a) k ?_]
    · filter_upwards [h] with θ d
      intro z
      exact continuous_star.continuousAt.tendsto.comp ((d (conj z)).const_mul (External.pref p))
    intro t ht
    rw [show conj (LogPlane.edge t) = LogPlane.edge t by simp [LogPlane.edge],
      lineFn,(ExchangeBox.line_limit hp hj a ht).1.limUnder_eq,(ExchangeBox.line_limit hp hj a ht).2]
    exact congrArg (fun z => conj z) (f.real t ht)

def orderedFn (p : Model) (i j : Vec) (q a : Bool) (v θ : ℝ) (z : ℂ) :=
  extend (Split.outside p i a v) z *
    (limUnder endFilter (fun w => innerBD p j q a θ w z)) / eta z ^ 4

def ordered (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : Orders.Field := fun θ w =>
  BDOrderBC.contour a (orderedFn p i j q a v θ) θ w.1 w.2

theorem explicit_density (hp : External.Physical p P) (ha : p.α ≠ 0)
    (hi : 0<mag i) (hj : 0<mag j) (q a : Bool) (v : ℝ) :
    ∀ᶠ θ in pos0, orderedFn p i j q a v θ = extend (mixedFn p i j q a v) := by
  have := SoftRetarded.path_limit.neBot
  have m := ((lifting (outside_grade (p:=p) hi a v)).mul
    (lifting (line_grade hj q a hp ha))).div_time 4
  rw [identify (W:=mixedFn p i j q a v) m.grade.diff ?_]
  · filter_upwards [inner_limit hp ha hj q a] with θ h
    funext z
    rw [orderedFn,(h z).limUnder_eq]
  intro t ht
  rw [m.real _ ht,mixedFn]
  ring

theorem ordered_rel (hp : External.Physical p P) (ha : p.α ≠ 0)
    (hi : 0<mag i) (hj : 0<mag j) (q a : Bool) (v : ℝ) :
    Rel (Orders.A.mixed p i j q a v) (ordered p i j q a v) := by
  filter_upwards [nested_rel hi hj q a v hp ha,explicit_density hp ha hi hj q a v] with θ h u
  simpa only [ordered,u,nested] using h

end MWZ.BDOrderA.Native
