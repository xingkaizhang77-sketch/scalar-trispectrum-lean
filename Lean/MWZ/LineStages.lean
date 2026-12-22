module
public import MWZ.LineSeparate
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.External
open MWZ.Window MWZ.Window.Split Clock.Bulk.SoftRetarded MWZ.FiniteCollapsed MWZ.Spectrum MWZ.Span MWZ.Order
variable {n : ℕ} {p : Model} {P : Bool → Wave} {G : Weight n} (r : Fin n)
   {e x : ℝ} {s : Vec} (hp : Physical p P) (hs : 0<mag s) (hx : 0<x)

abbrev Page (n : ℕ) := Signs n → Times n → Cutoffs → ℂ
def staged (F : Page n) (e x : ℝ) :=
  ∑ a, Spectrum.full (fun y => limUnder endFilter (F a y)) e x

def Expands (F R : Page n) (p : Model) (P : Bool → Wave) (s : Vec)
    (G : Weight n) (r : Fin n) :=
  ∀ a y, y r < 0 →
    Tendsto (F a y) endFilter (𝓝 (G a y * removed p P (a r) (mag s) (y r))) ∧
    Tendsto (R (flip a) y) endFilter (𝓝 (conj (G a y * removed p P (a r) (mag s) (y r))))

include hx in
lemma stage_eq {F R : Page n} (h : Expands F R p P s G r) :
    staged F e x = integralLine p P G r e x (mag s) ∧ staged R e x = conj (staged F e x) := by
  have : NeBot endFilter := SoftRetarded.path_limit.neBot
  have a : staged F e x = integralLine p P G r e x (mag s) := by
    apply Finset.sum_congr rfl
    intro b _
    apply integral_congr_ae
    filter_upwards [supp _ (neg_lt_zero.mpr hx)] with y hy
    simp only [Spectrum.weighted,(h b y (inside (neg_lt_zero.mpr hx) hy r).2).1.limUnder_eq]
  refine ⟨a,?_⟩
  rw [a,integralLine,map_sum,staged]
  symm
  apply Fintype.sum_equiv flip
  intro b
  rw [Spectrum.full,Spectrum.full,← integral_conj]
  apply integral_congr_ae
  filter_upwards [supp _ (neg_lt_zero.mpr hx)] with y hy
  have j : conj (damping e ‖y‖) = damping e ‖y‖ := by simp [damping,← exp_conj]
  simp only [Spectrum.weighted,(h b y (inside (neg_lt_zero.mpr hx) hy r).2).2.limUnder_eq,map_mul,j]

variable {g : Action.Grad} {pot f v : Wave} (h : EOM p g pot f v) {i j : Vec}

include hp hs h
theorem direct_stage (i j : Vec) (z : Option Bool) :
    Expands (rawT p (f 0) i j s true z) (rawT p (f 0) i j s false z)
      p P s (Split.direct p i j true z) 0 := by
  intro a y hy
  have d := (hp.actual s hs (a 0) (y 0) hy).const_mul (Split.direct p i j true z a y)
  refine ⟨d.congr' (.of_forall fun w => (reduceT h hs true i z a y w).symm),?_⟩
  apply (Complex.continuous_conj.continuousAt.tendsto.comp d).congr'
  exact .of_forall fun w => by
    simp only [Function.comp_apply,reduceT h hs,map_mul,direct_flip,line_flip];rfl

theorem mixing_stage (i : Vec) (hj : 0<mag j) (z : Bool) :
    Expands (rawU p (f 0) i j s true z) (rawU p (f 0) i j s false z)
      p P s (Split.mixed p i j true z) 0 := by
  intro a y hy
  have d := (hp.actual s hs (a 0) (y 0) hy).const_mul (Split.mixed p i j true z a y)
  refine ⟨d.congr' (.of_forall fun w => (reduceU h hs hj true i z a y w).symm),?_⟩
  apply (Complex.continuous_conj.continuousAt.tendsto.comp d).congr'
  exact .of_forall fun w => by
    simp only [Function.comp_apply,reduceU h hs hj,map_mul,mixed_flip,line_flip];rfl
end MWZ.External
