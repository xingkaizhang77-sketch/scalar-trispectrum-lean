module
public import MWZ.InclineEnds
/-! Read the finite homogeneous coefficient, with independent inclinations even for the two SK branches and the two heavy-field orientations. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Incline
open Clock.BD Clock.BD.Schlafli Clock.Bulk.SoftRetarded

open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.Local MWZ.FiniteCollapsed
abbrev Angles := Bool → Bool → Bool → ℝ
variable (p : Model) {j : Vec} (hj : 0 < mag j) (q y : Bool)
def readMix (A : Angles) (a b v : ℝ) :=
  let k := mag j
  let H := vacuumAt p hj
  extNorm k * (Flux.coef k v * main p H q y true (A q y true) a b -
    I * conj (Flux.coef k (-v)) * main p H q y false (A q y false) a b)

def delta (A : Angles) (a b v : ℝ) :=
  readMix p hj q true A a b v + readMix p hj q false A a b v

variable {ι : Type} {f : Filter ι} {a b : ι → ℝ} {A : ι → Angles} (ha : Tendsto a f atBot)
    (hb : Tendsto b f atTop) (hA : ∀ q y s, ∀ᶠ i in f, A i q y s ∈ angles)
include ha hb hA

theorem per_source (v : ℝ) :
    Tendsto (fun i => readMix p hj q y (A i) (a i) (b i) v -
      Flux.value p hj q y (timeAt (mag j) (b i)) v) f (𝓝 0) := by
  have d (s : Bool) := error p (vacuumAt p hj) q y s ha hb (hA q y s)
  have e := (((d true).const_mul (Flux.coef (mag j) v)).sub
    ((d false).const_mul (I * conj (Flux.coef (mag j) (-v))))).const_mul (extNorm (mag j))
  simp only [mul_zero,sub_zero] at e
  apply e.congr'
  exact .of_forall fun i => by
    simp only [readMix,Flux.value,Flux.finite,Flux.coeffAt,ite_true,Bool.false_eq_true,ite_false]
    ring

theorem coefficient (hp : 0 < p.l) (v : ℝ) :
    Tendsto (fun i => delta p hj q (A i) (a i) (b i) v) f (𝓝 (Flux.final p (mag j) q v)) := by
  have e := ((per_source p hj q true ha hb hA v).add (per_source p hj q false ha hb hA v)).add
    ((Flux.eval v p hj q hp).comp ((to_past hj).comp hb))
  rw [add_zero,zero_add] at e
  apply e.congr'
  exact .of_forall fun i => by simp only [Function.comp_apply,delta]; ring

theorem residue (hp : 0 < p.l) (s : Bool) (v : ℝ) :
    Tendsto (fun i => Flux.spread p (delta p hj q (A i) (a i) (b i)) s v)
      f (𝓝 (Flux.residue p (mag j) q s v)) :=
  ((((coefficient p hj q ha hb hA hp v).const_mul 2).neg.div_const (2*Δ v)).const_mul
    (Moving.phase s * Split.multiplier p)).neg

end MWZ.Incline
