module
public import MWZ.BDOrderBCContact
public import MWZ.BDOrderAGreen
/-! Complex-time integration by parts for two already integrated lines.
The early surface is tested at fixed positive angle. The actual upper
surface is kept in the identity. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.Switching (eqOp)
open MWZ.BDOrderA (slope volumeZ flux body)
variable {k t : ℝ} {i : Vec}

lemma Grade.vanish (f : Grade a F r) (hr : r<0) :
    ∀ᶠ θ in pos0, Tendsto (fun T => F (pt a (Real.log (-T)) θ)) atBot (𝓝 0) := by
  obtain ⟨δ,_,_,_,u,_,h,b⟩ := f.decay hr
  filter_upwards [Ioo_mem_nhdsGT u] with θ hθ
  obtain ⟨K,j⟩ := b.bound h hθ.1 hθ.2.le
  have v : Tendsto (fun x => Real.exp (K-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (show Tendsto (fun x : ℝ => K-x) atTop atBot from
      tendsto_atBot.2 fun v => (eventually_ge_atTop (K-v)).mono fun _ h => by linarith)
  exact (squeeze_zero_norm' (eventually_ge_atTop 0 |>.mono j) v).comp early_log

lemma potential (a : Bool) (k m : ℝ) : Grade a (LogPlane.V k m) 0 := by
  have g := (etaBound a).scale (k:ℂ)
  have j := g.mul g
  rw [zero_add] at j
  exact (j.add (fixed a _)).congr fun z => by rw [LogPlane.V,pow_two]

lemma Grade.differentiated {k m : ℝ} (f : Grade a F r) (hr : 0≤r)
    (d : Grade a (eqOp (LogPlane.V k m) F) r) : Grade a (deriv F) r := by
  let Y := fun z => deriv F z * volumeZ z
  have j (z) : HasDerivAt Y
      ((eqOp (LogPlane.V k m) F z - LogPlane.V k m z * F z)/(eta z)^3) z := by
    apply (((f.diff.deriv z).hasDerivAt.mul (BDOrderA.vol_der z))).congr_deriv
    simp only [eqOp,volumeZ,div_eq_mul_inv]
    ring
  have y : Differentiable ℂ Y := fun z => (j z).differentiableAt
  have g := (potential a k m).mul f
  rw [zero_add] at g
  have u : Grade a (deriv Y) r := ((d.sub g).div_time 3).congr fun z => (j z).deriv.symm
  have v := u.primitive_bound
  rw [max_eq_right hr] at v
  have w : Grade a Y r :=
    (v.add ((fixed a (Y 0)).mono hr)).congr fun z => (primitive_affine y z).symm
  apply w.time.time.time.congr
  intro z
  have hn : eta z ≠ 0 := neg_ne_zero.mpr (exp_ne_zero z)
  simp only [Y,volumeZ]
  field_simp

lemma lamp_bound (a : Bool) (hi : 0<mag i) :
    Grade a (LogPlane.lamp a i false) (-mag i) ∧ Grade a (slope a i) (-mag i) := by
  have g := (plane_bound hi a).scale (extNorm (mag i))
  have e := (etaBound a).scale ((mag i:ℂ)^2)
  have t := ((fixed a 1).add ((etaBound a).scale (I*(mag i:ℂ)*Dyson.branchSign a)))
  have c := t.mul g
  have j := (e.mul g).time
  rw [zero_add] at c j
  refine ⟨c.congr ?_,j.congr ?_⟩
  · intro z
    simp only [LogPlane.lamp,Bool.false_eq_true,ite_false,planeWave]
    ring
  intro z
  rfl

lemma flux_bound (hi : 0<mag i) (f : Grade a F 0) (g : Grade a G r)
    (df : Grade a (deriv F) 0) (dg : Grade a (deriv G) r) :
    Grade a (flux a i F G) (r+-mag i) := by
  obtain ⟨l,h⟩ := lamp_bound a hi
  have u := (df.mul l).add (f.mul h)
  rw [zero_add] at u
  have v := (dg.mul f).mul l
  rw [add_zero] at v
  apply ((((g.mul u).sub v).div_time 3)).congr
  intro z
  rw [BDOrderA.flux,volumeZ,div_eq_mul_inv,mul_comm]

theorem along_parts (hi : 0<mag i) (f : Grade a F 0) (g : Grade a G r)
    (df : Grade a (deriv F) 0) (dg : Grade a (deriv G) r)
    (j : r<mag i) (q k m : ℝ) :
    (∀ w : Cutoffs, w.a<w.b → ∀ θ, Switching.trace (sloped w θ) a (body a i q k m F G) =
      flux a i F G (LogPlane.edge w.b) - flux a i F G (pt a (Real.log (-w.a)) θ)) ∧
    ∀ᶠ θ in pos0, Tendsto (fun T => flux a i F G (pt a (Real.log (-T)) θ)) atBot (𝓝 0) := by
  refine ⟨?_,(flux_bound hi f g df dg).vanish (by linarith)⟩
  intro w hw θ
  rw [BDOrderA.green a i q k m (sloped w θ) hw.le f.diff g.diff,startPoint hw,endPoint]

end MWZ.BDOrderBC
