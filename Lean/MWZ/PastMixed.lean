module
public import MWZ.PastDirect
/-! Anchor the two-time comparison at twice the damping, making the
kernel vanish on the moving boundary. No limit interchange is used. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Past
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe MWZ.Spectrum MWZ.FiniteCollapsed
variable (p : Model) {k l : Vec} (hk : 0<mag k) (hl : 0<mag l) (q u : Bool)
  {v e : ℝ}

def gap (e : ℝ) (t : Times 2) := Tilt.switch e t - simple (2*e) ‖t‖

lemma equalTime (e : ℝ) (t : Times 2) (h : t 0 = t 1) : gap e t = 0 := by
  have y : ‖t‖ = ‖t 1‖ := by
    apply le_antisymm _ (norm_le_pi_norm t 1)
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    fin_cases i <;> simp [h]
  simp only [gap,Tilt.switch,Tilt.length,Fin.sum_univ_two,h,simple,ofReal_exp,ofReal_neg,
    ofReal_mul,ofReal_add,ofReal_ofNat,y]
  ring_nf

def mixedTest (k l : Vec) (q y : Bool) (v e : ℝ) (t : Times 2) :=
  gap e t * Tilt.signedEnd v (Split.mixed p k l q y) 0 t

def mixedDiff (k l : Vec) (q y : Bool) (v e : ℝ) :=
  ∫ t, mixedTest p k l q y v e t ∂Window.base Tilt.allTime 2

include hk hl in
theorem mixed_diff (y : Bool) (he : 0<e) (he' : e≤1) :
    Integrable (mixedTest p k l q y v e) (Window.base Tilt.allTime 2) ∧
    mixedDiff p k l q y v e =
    Tilt.momentValue e v (Split.mixed p k l q y) 0 - endAt simple (2*e) v (Split.mixed p k l q y) 0 := by
  obtain ⟨R⟩ := available p
  let d := min (mag k) (mag l)
  let D := max (mag k) (mag l)
  have hd : 0<d := lt_min hk hl
  have hD : 0<D := hk.trans_le (le_max_left _ _)
  have i : Band d D k := ⟨min_le_left _ _,le_max_left _ _⟩
  have j : Band d D l := ⟨min_le_right _ _,le_max_right _ _⟩
  have b := (Tilt.arm_degrees R d D).2
  have r (w : Cutoffs) := mix_reg w p k l hl q y
  have f := Tilt.abs_moment he he' r b (fun _ => Tilt.double R hd hD i j q v y)
  have g := pure_int r b (fun _ => Tilt.double R hd hD i j q v y) (2*e) (by positivity)
  have a : mixedTest p k l q y v e = (fun t => Tilt.signed e v (Split.mixed p k l q y) 0 t -
      simple (2*e) ‖t‖ * Tilt.signedEnd v (Split.mixed p k l q y) 0 t) := by
    funext t
    rw [mixedTest,gap,sub_mul,Tilt.signed]
  rw [mixedDiff,a,integral_sub f g]
  exact ⟨f.sub g,rfl⟩

def combined (k l : Vec) (e : ℝ) :=
  ∑ y : Bool, (mixedDiff p k l (!q) y (index p.m (!u)) e +
               mixedDiff p l k (!q) y (index p.m (!u)) e)

include hk hl in
theorem separation (he : 0<e) (he' : e≤1) :
    (∑ z, Tilt.valued p q u k l e z) =
      plain p q u k l (2*e) + (directPart p q u k l e - directPart p q u k l (2*e))
        + combined p q u k l e := by
  simp only [plain,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
    direct_eq,directPart,combined,fun y => (mixed_diff (v := index p.m (!u)) p hk hl (!q) y he he').2,
    fun y => (mixed_diff (v := index p.m (!u)) p hl hk (!q) y he he').2]
  simp only [Tilt.valued,Tilt.sumEnd,moment]
  abel
end MWZ.Past
