module
public import Clock.InitialDiagonal
public import Clock.InitialAlgebra
public import Clock.BDModeReverse
/-! Uniform control of both signed surface terms up to and including
the folded endpoint. The vanishing of the reflected plane wave enters
only the term with frequency x−r. -/
open Complex Filter Asymptotics Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial
open InIn

variable {a r m s d : ℝ} {u du v dv : Wave}

theorem shape_fast (m s d : ℝ) : FastFamily r a (shape r m s d) := by
  have i := FastFamily.inv (r := r) (a := a)
  have b := FastFamily.const (r := r) (a := a) (fun x => (x:ℂ)^2-I*s*x*(d*I*r)) (by fun_prop)
  have c := FastFamily.const (r := r) (a := a) (fun x => d*I*r-(Δ m-1)*I*s*x) (by fun_prop)
  have f := FastFamily.const (r := r) (a := a) (fun _ => Δ m-1) continuous_const
  convert (b.add (c.mul i)).add ((f.mul i).mul i) using 1
  ext x T : 2
  unfold shape
  ring

theorem C_fast (l : ℝ) (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m ≠ 0) :
    FastFamily r a (fun _ T => C l r u (-T) 0) :=
  FastFamily.of_bound ((past_limit l hu bd hm).isBigO_one ℝ)
    (time_rate l hu bd hm le_rfl) (C_regular l hu bd hm)

theorem part_fast (l : ℝ) (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hv : Free r (Δ m) v dv) (bg : BDData r (-s) v dv)
    (hr : 0 < r) (hm : m ≠ 0) (hd : d^2=1) :
    FastFamily r a (part l r m s d u du v) :=
  ((shape_fast m s d).mul (FastFamily.of_bound (demod_bound bd) (demod_rate hu bd hr hd)
    (demod_regular hu hr hd))).mul (C_fast l hv bg hm)

theorem part_slow (l : ℝ) (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hv : Free r (Δ m) v dv) (bg : BDData r (-s) v dv)
    (hr : 0 < r) (hm : m ≠ 0) (hs : s^2=1) :
    SlowFamily r a (part l r m s s u du v) :=
  ((shape_fast m s s).slow_mul (SlowFamily.of_bound (reverse_decay hu bd hr hs)
    (demod_regular hu hr hs).continuousOn)).mul_fast (C_fast l hv bg hm)

theorem freq_bound (hr : 0<r) (hs : s^2=1) {x : ℝ} (hx : r ≤ x) :
    r ≤ |freqAt r s (-s) x| := by
  rw [freqAt,show s*x- -s*r=s*(x+r) by ring,abs_mul,← Real.sqrt_sq_eq_abs s,hs,Real.sqrt_one,
    one_mul,abs_of_pos (by linarith : 0 < x+r)]
  linarith

theorem branch_integrable (l : ℝ) (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hv : Free r (Δ m) v dv) (bg : BDData r (-s) v dv)
    (hr : 0 < r) (hm : m ≠ 0) (hs : s^2=1) {x e : ℝ} (hx : r ≤ x) (he : 0 < e) :
    IntegrableOn (fun T => weightAt e T * (single m x s u du T * C l r v (-T) 0)) (Ioi 1) := by
  obtain ⟨_,_,f⟩ := part_fast (a := x) l hu bd hv bg hr hm hs
  obtain ⟨_,_,g⟩ := part_fast (a := x) l hu bd hv bg hr hm (neg_sq s |>.trans hs)
  simp_rw [resolve l m x e _ u du v hr hs]
  exact ((f x ⟨hx,le_rfl⟩).integrable m _ he).add ((g x ⟨hx,le_rfl⟩).integrable m _ he)

end Clock.Bulk.SK.Initial
