module
public import MWZ.QuarticKernel
/-! The normalized error is dominated uniformly on the full regulated contour. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}


variable (a : Bool) (hp : External.Physical p P)
lemma weight_family (p : Model) : Family (fun _ => weight p a) :=
  ((Family.const (C p a)).mul (Family.power (ix p.l))).mul (Family.power (-4))

lemma env_family (p : Model) (v : ℝ) : Family (fun _ => env p a v) :=
  let h := (L_family (p:=p) a).fixed
  (weight_family a p).mul ((((Family.const (A p v)).mul (Family.power (Δ v))).mul
    (Family.const N)).mul (h.mul h))

include hp
lemma kernel_family : Family (kernel p a) :=
  let l := L_family (p:=p) a
  let h := l.fixed
  let g := physical_family a hp
  (weight_family a p).mul (((g.mul l).mul (h.mul h)).add ((g.fixed.mul h).mul (l.mul l)))

lemma base_family : Family (fun _ => base p a) :=
  let h := (L_family (p:=p) a).fixed
  let n := Family.const N
  (weight_family a p).mul ((((analytic_family p).mul n).mul (h.mul h)).add
    (((physical_family a hp).fixed.mul h).mul (n.mul n)))

lemma err_family : Family (err p P a) :=
  let h := (L_family (p:=p) a).fixed
  let g := physical_family a hp
  (weight_family a p).mul ((((E_family a hp).mul (Family.const N)).mul (h.mul h)).add
    ((D_family p a).mul ((g.mul (h.mul h)).add ((g.fixed.mul h).mul
      ((L_family (p:=p) a).add (Family.const N))))))

lemma err_zero (t : ℝ) (ht : t<0) :
    Tendsto (fun k => err p P a k t) pos0 (𝓝 0) := by
  have g : Tendsto (fun k => G p a k t) pos0 (𝓝 (M p t)) := Triad.analytic_limit hp a ht
  have z := ((g.mul_const (H a t * H a t)).add
    (((L_limit a t).add_const N).const_mul (G p a 1 t * H a t)))
  simpa only [err,zero_mul,add_zero,mul_zero] using ((((E_zero a hp ht).mul_const N).mul_const
    (H a t * H a t)).add ((D_zero p a t).mul z)).const_mul (weight p a t)

theorem past_error (he : 0<e) (hb : B<0) :
    Tendsto (fun k => val e B (err p P a k)) pos0 (𝓝 0) :=
  under he hb (err_family a hp) (err_zero a hp)
end MWZ.Quartic
