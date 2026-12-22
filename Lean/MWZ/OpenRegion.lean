module
public import MWZ.OpenStrip
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Recover the two selected SK signs from a time-ordered half integral and transfer the tail estimate to its actual conformal measure. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable {ι : Type} {l₀ : Filter ι} {E B : ι → ℝ} {b : ℝ}
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)
variable (H : Path l₀ E B b) (o : Bool)

def arm (k l : Vec) (e : ℝ) (x : Times 2) :=
  simple e ‖x‖ * Tilt.signedEnd v (Branch.block p k l q a₀ y) 0 x

lemma arm_eq (k l : Vec) (b : Bool) {t z : ℝ} (hz : 0<z) (ht : z<t) (e : ℝ) :
    jac t * jac z * arm p q y a₀ v k l e (pair b t z) =
      ∑ a, Past.part e 0 t 0 * Past.first p k l q y v b a t *
        Branch.selected p q k l y v a₀ (!b) a z := by
  have u := hz.trans ht
  have h : ‖pair b t z‖ = t := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg u.le]
      intro i
      cases b <;> fin_cases i <;> simp [Past.pair,Real.norm_of_nonneg hz.le,Real.norm_of_nonneg u.le,ht.le]
    · have j := norm_le_pi_norm (pair b t z) (if b then 0 else 1)
      cases b <;> simpa [Past.pair,Real.norm_of_nonneg u.le] using j
  rw [arm,h,mul_left_comm,Branch.arm_eq p q k l y v a₀ b ht,Finset.mul_sum]
  simp only [mul_assoc,Past.part,simple,pow_zero,one_mul,ofReal_zero,sub_zero]

def sliceEnd (d a : Bool) := endpoint (earlier_bound p q y v hl eq d a).some
  (Branch.selected p q k l y v a₀ (!d) a) o b

def region (k l : Vec) (d : Bool) (e b c : ℝ) :=
  ∫ t in wedge d, (gate b c o).indicator (arm p q y a₀ v k l e) t ∂Rate.space

include hl eq H in
theorem region_limit [l₀.IsCountablyGenerated] (d : Bool) (ho : d = true → o = false) :
    Tame l₀ o (fun x => region p q y a₀ v o k l d (E x) (B x))
      (fun c => sliceEnd (b:=b) p hl eq q y a₀ v o d true c + sliceEnd (b:=b) p hl eq q y a₀ v o d false c) := by
  let A (a : Bool) := (earlier_bound p q y v hl eq d a).some
  have L (a : Bool) := Branch.later_bound p hl eq q y a₀ v d a
  have t (a : Bool) := line_limit (A a) (L a) H o
  apply ((t true).add (t false)).change
  filter_upwards [H.shrinks.eventually self_mem_nhdsWithin,
    eventually_all.mpr (fun a => line_int (A a) (L a) H o)] with x hE h
  intro c
  have he := mem_Ioi.mp hE
  have g : Integrable (arm p q y a₀ v k l (E x)) Rate.space := Rate.pure p hl eq q y a₀ v he
  let f (a : Bool) := line (Past.first p k l q y v d a)
    (Branch.selected p q k l y v a₀ (!d) a) o (E x) (B x) c
  change (∫ z in Ioi (0:ℝ), f true z) + (∫ z in Ioi (0:ℝ), f false z) = _
  rw [← Fintype.sum_bool (fun a => ∫ z in Ioi (0:ℝ), f a z),
    ← integral_finsetSum _ (fun a _ => show Integrable (f a) (volume.restrict (Ioi 0)) from h a c),region,
    ordered d (g.indicator (gate_ms _ _ _))]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  have hd (t : ℝ) (ht : t ∈ Ioi (max z 1)) :=
    restrict (B x) c o d ho (lt_of_le_of_lt (le_max_left _ _) (mem_Ioi.mp ht))
  by_cases hx : z ∈ strip (B x) c o
  · have j (a : Bool) := ((A a).pearly_int (z:=z) he).mul_const
      (Branch.selected p q k l y v a₀ (!d) a z)
    simp only [f,line,indicator_of_mem hx,Early.tailValue,← integral_mul_const]
    rw [← integral_finsetSum _ (fun a _ => j a)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [indicator_of_mem ((hd t ht).mpr hx)]
    exact (arm_eq p q y a₀ v k l d hz (lt_of_le_of_lt (le_max_left _ _) (mem_Ioi.mp ht)) _).symm
  · simp only [f,line,indicator_of_notMem hx, Finset.sum_const_zero]
    symm
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    rw [indicator_of_notMem (mt (hd t ht).mp hx),mul_zero]
end MWZ.OpenEnd
