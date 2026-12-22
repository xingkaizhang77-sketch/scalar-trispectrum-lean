module
public import MWZ.FluxAnswer
/-! Connect the endpoint evaluation to the exact difference between
the integrated raw and integration-by-parts halves of the local term. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Flux
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.Local
variable (p : Model) {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) (q b : Bool) {v a : ℝ}
def spread (p : Model) (Z : ℝ → ℂ) : Block :=
  fun b v => -(Moving.phase b * multiplier p * pinch (Δ v) (2 * Z v))
def lead (p : Model) (k : ℝ) (q : Bool) (v : ℝ) :=
  let E := Split.endpoint p q v
  E.u * (extNorm k^2 / Clock.s E.w) -
  multiplier p * pinch (Δ v) (2 * (amount p k q true v + amount p k q false v))
def leading (p : Model) (k : ℝ) (q : Bool) (t : ℝ) : Block := fun b v =>
  Moving.phase b * lead p k q v * oscill (Split.freq p q) v t
def residue (p : Model) (k : ℝ) (q : Bool) := spread p (final p k q)
def fromEnd (p : Model) (i j : Vec) (q : Bool) (w : Cutoffs) : Block :=
  edge p i j q w - leading p (mag j) q w.b
def atStart (a : ℝ) := spread p (fun v => value p hj q true a v + value p hj q false a v)

lemma same (eq : mag i = mag j) (y : Bool) (w : Cutoffs) (v : ℝ) :
    last p i q y v w = last p j q y v w := by
  let C (r : ℝ) :=
    if h : 0 < r then
      let W := w.window 0 p.m
      let L := (BD.Schlafli.vacuum h (m := p.m) (Action.mu_pos p.principal).ne').kernel
      let G := W.solve (backward W L (Split.source p r q y true))
        (Split.source p r q y false) (regular p _ _ _ _)
      let U := Dyson.leg r false
      flux (Δ v) (Bulk.power (Δ v)) U.f U.v G.f G.v w.b +
        if y then srcCoef p q y / 2 * ((-1/(w.b:ℂ))^3 * Bulk.power (Δ v) w.b *
          Bulk.power (ix (Split.freq p q)) w.b * (U.f*U.f) w.b) else 0
    else 0
  exact congrArg C eq

lemma closed (ha : a < 0) (eq : mag i = mag j) (v : ℝ) (t : ℝ) (ht : t < 0) :
    fromEnd p i j q (restrictTo a t ha ht) b v =
    -(Moving.phase b * multiplier p * pinch (Δ v) (2 *
      ((movingEnd p hj q true a ha false v t - amount p (mag j) q true v * oscill (Split.freq p q) v t) +
      (movingEnd p hj q false a ha false v t - amount p (mag j) q false v * oscill (Split.freq p q) v t)))) := by
  simp only [fromEnd,Pi.sub_apply,Local.edge,localCT,common,same p q eq]
  simp only [last,dite_eq_left hj,
    movingEnd,dite_eq_left ht,leading,lead,oscill,ct,pinch,restrictTo]
  simp only [Split.endpoint]
  ring

theorem late (eq : mag i = mag j) (ha : a < 0) (hv : v^2=p.m^2) :
    Tendsto (fun t => if ht : t < 0 then fromEnd p i j q (restrictTo a t ha ht) b v else 0)
      future (𝓝 (atStart p hj q a b v)) := by
  have z := ((last_value p hj q true ha hv false).add (last_value p hj q false ha hv false))
  have d := (((z.const_mul 2).neg.div_const (2*Δ v)).const_mul (Moving.phase b * multiplier p)).neg
  apply d.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [dite_eq_left (mem_Iio.mp ht),closed p hj q b ha eq,pinch]

theorem past (hl : 0 < p.l) (v : ℝ) :
    Tendsto (fun a => atStart p hj q a b v) atBot (𝓝 (residue p (mag j) q b v)) :=
  ((((eval v p hj q hl).const_mul 2).neg.div_const (2*Δ v)).const_mul (Moving.phase b * multiplier p)).neg

lemma lower (v t : ℝ) :
    leading p (mag j) q t true v + leading p (mag j) q t false v = 0 := by
  simp [leading,Moving.phase,MWZ.sign]

lemma nonzero (hk : 0 < mag j) (hl : 0 < p.l) (ha : p.α ≠ 0) (hz : p.c ≠ 0)
    (hc : p.c ≠ 1) (hv : v^2=p.m^2) : residue p (mag j) q b v ≠ 0 := by
  have r := final_ne v p q hk hl ha hz hv
  have n : Δ v ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  have u := ofReal_ne_zero.mpr p.scale_pos.ne'
  have x : (1:ℂ) - p.c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hc.symm)
  have y := ofReal_ne_zero.mpr hl.ne'
  cases b <;> simp [residue,spread,Moving.phase,MWZ.sign,pinch,multiplier,u,x,y,r,n]
end MWZ.Flux
