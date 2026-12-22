module
public import MWZ.EndMask
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Branch
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Past
variable (p : Model) {k l : Vec} (hk : 0<mag k) (hl : 0<mag l) (q : Bool) {v e : ℝ}
def mixedTest (k l : Vec) (q y a₀ : Bool) (v e : ℝ) (t : Times 2) :=
  gap e t * Tilt.signedEnd v (block p k l q a₀ y) 0 t

def mixedDiff (k l : Vec) (q y a₀ : Bool) (v e : ℝ) :=
  ∫ t, mixedTest p k l q y a₀ v e t ∂Window.base Tilt.allTime 2

include hk hl in
theorem mixed_diff (y a₀ : Bool) (he : 0<e) (he' : e≤1) :
    Integrable (mixedTest p k l q y a₀ v e) (Window.base Tilt.allTime 2) ∧
    mixedDiff p k l q y a₀ v e =
    Tilt.momentValue e v (block p k l q a₀ y) 0 - endAt simple (2*e) v (block p k l q a₀ y) 0 := by
  obtain ⟨R⟩ := available p
  let d := min (mag k) (mag l)
  let D := max (mag k) (mag l)
  have hd : 0<d := lt_min hk hl
  have hD : 0<D := hk.trans_le (le_max_left _ _)
  have i : Band d D k := ⟨min_le_left _ _,le_max_left _ _⟩
  have j : Band d D l := ⟨min_le_right _ _,le_max_right _ _⟩
  have b := (Tilt.arm_degrees R d D).2
  have r (w : Cutoffs) := regular p (k:=k) hl q a₀ y w
  have f := Tilt.abs_moment he he' r b (fun _ => double R hd hD i j q a₀ v y)
  have g := pure_int r b (fun _ => double R hd hD i j q a₀ v y) (2*e) (by positivity)
  have a : mixedTest p k l q y a₀ v e = (fun t => Tilt.signed e v (block p k l q a₀ y) 0 t -
      simple (2*e) ‖t‖ * Tilt.signedEnd v (block p k l q a₀ y) 0 t) := by
    funext t
    rw [mixedTest,gap,sub_mul,Tilt.signed]
  rw [mixedDiff,a,integral_sub f g]
  exact ⟨f.sub g,rfl⟩

variable (k l : Vec) (y : Bool) (v : ℝ)

def selected (a₀ b a : Bool) (t : ℝ) :=
  jac t * (∑ r, (if b then mask a₀ r else mask a₀ a) * vertex p k l q y v b t r) * massive (!a) (mag l) p.m t

lemma arm_eq (a₀ b : Bool) {t z : ℝ} (ht : z<t) :
    jac t * jac z * Tilt.signedEnd v (block p k l q a₀ y) 0 (pair b t z) =
      ∑ a, first p k l q y v b a t * selected p q k l y v a₀ (!b) a z := by
  have d {x w : ℝ} (h : x<w) (a c : Bool) :
      rline (BD.Schlafli.mode (mag l) p.m) (-w) (-x) a c =
        massive a (mag l) p.m w * massive (!a) (mag l) p.m x := by
    unfold rline
    rw [heavy_eq]
    cases a <;> cases c <;> simp [propagator,massive,not_lt.mpr h.le]
  have u {x w : ℝ} (h : x<w) (a c : Bool) :
      rline (BD.Schlafli.mode (mag l) p.m) (-x) (-w) c a =
        massive a (mag l) p.m w * massive (!a) (mag l) p.m x := by
    unfold rline
    rw [heavy_eq]
    cases a <;> cases c <;> simp [propagator,massive,h,mul_comm]
  have h (a c : Bool) (r : Times 2) :
      Window.prop p l ![a,c] r 0 1 = rline (BD.Schlafli.mode (mag l) p.m) (r 0) (r 1) a c := rfl
  rw [Tilt.signedEnd,split2]
  cases b
  · simp only [Fintype.sum_bool,block,Split.mixed,first,selected,Past.vertex,Past.pair,h,mid,Window.Late.mix,
      Bool.not_false,Bool.false_eq_true,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_one,u ht]
    ring
  · simp only [Fintype.sum_bool,block,Split.mixed,first,selected,Past.vertex,Past.pair,h,mid,Window.Late.mix,
      Bool.not_true,Bool.false_eq_true,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_one,d ht]
    ring

theorem pair_eq (a₀ b : Bool) {t z : ℝ} (hz : 0<z) (ht : z<t) (e : ℝ) :
    jac t * jac z * mixedTest p k l q y a₀ v e (pair b t z) =
      ∑ a, D e z t 0 * first p k l q y v b a t * selected p q k l y v a₀ (!b) a z := by
  rw [mixedTest,gap_eq b hz ht,mul_left_comm,arm_eq p q k l y v a₀ b ht,Finset.mul_sum]
  simp only [mul_assoc]
end MWZ.Branch
