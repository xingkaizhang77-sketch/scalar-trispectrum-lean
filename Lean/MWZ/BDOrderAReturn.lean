module
public import MWZ.BDOrderAContact
public import MWZ.BDOrderARead
/-! Return the whole finite window, including the sign of the ordering
jump, to real endpoints before using the real Green reduction. The
angular path with a real initial endpoint is only the intermediate path,
not the BD ray. The comparison with the ray follows at every positive
switch while the final endpoint is still fixed. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA
open MWZ.LogPlane MWZ.Window
set_option maxHeartbeats 1000000

variable {w : Cutoffs} (g : Path w) (hg : sameEnds g (straight w)) (p : Model)
  {j : Vec} (hj : 0<mag j) (q y a : Bool)

def mixed (j : Vec) (q y a : Bool) (z : ℂ) :=
  line g a true (mag j) p.m (LogPlane.mix p true 0 q j y) z +
  line g a false (mag j) p.m (LogPlane.mix p false 0 q j y) z

lemma mixed_diff : Differentiable ℂ (mixed g p j q y a) :=
  (line_diff g a true _ _ _).add (line_diff g a false _ _ _)

include hg hj
lemma one_real (b : Bool) {t : ℝ} (ht : t∈Icc w.a w.b) :
    line g a b (mag j) p.m (LogPlane.mix p b 0 q j y) (LogPlane.edge t) =
      Split.inner w p j q y a b t := by
  have l := congrArg Prod.fst (hg b)
  have u := congrArg Prod.snd (hg b)
  dsimp only [endpoints] at l u
  unfold line
  rw [l,u]
  change line (straight w) a b _ _ _ ((straight w).z a t) = _
  rw [line_exact _ _ _ _ _ _ _ ht,Split.inner]
  apply integral_congr_ae
  filter_upwards [(Dyson.conformal w).support] with x hx
  have n : x<0 := (Dyson.conformal w).negative x hx
  have hm : p.m≠0 := (Action.mu_pos p.principal).ne'
  rw [← mul_assoc,show (straight w).jac b x * _ = _ from mix_real w p b 0 q hj n y,
    real_bond _ _ hj hm (ht.2.trans_lt w.hb) n]
  simp only [LogPlane.switch,zero_mul,neg_zero,Real.exp_zero,ofReal_one,one_mul]
  rfl

theorem mixed_real {t : ℝ} (ht : t∈Icc w.a w.b) :
    mixed g p j q y a (LogPlane.edge t) = (Split.hard w p hj q y a).f t := by
  rw [mixed,one_real g hg p hj q y a true ht,one_real g hg p hj q y a false ht]
  exact Split.contracted w p hj q y a ht

theorem mixed_velocity (hw : w.a<w.b) {t : ℝ} (ht : t∈Icc w.a w.b) :
    deriv (mixed g p j q y a) (LogPlane.edge t) = t*(Split.hard w p hj q y a).v t := by
  have n := ht.2.trans_lt w.hb
  have u := ((Split.hard w p hj q y a).first t n).hasDerivWithinAt (s:=Icc w.a w.b)
  have z := (((mixed_diff g p (j:=j) q y a (LogPlane.edge t)).hasDerivAt).scomp t
    (edge_der n)).hasDerivWithinAt (s:=Icc w.a w.b)
  have m := u.congr (f₁:=mixed g p j q y a ∘ LogPlane.edge)
    (fun _ hx => mixed_real g hg p hj q y a hx) (mixed_real g hg p hj q y a ht)
  have f := uniqueDiffOn_Icc hw t ht
  have r := (z.derivWithin f).symm.trans (m.derivWithin f)
  rw [smul_eq_mul] at r
  rw [← r,mul_inv_cancel_left₀ (ofReal_ne_zero.mpr n.ne)]

theorem flux_real (v : ℝ) (hw : w.a<w.b) {t : ℝ} (ht : t∈Icc w.a w.b) :
    flux a j (fun z => exp (Δ v*z)) (mixed g p j q y a) (LogPlane.edge t) =
    Split.boundary w p hj q y a v t := by
  have n := ht.2.trans_lt w.hb
  have k := Switching.K_real a hj n
  have h : deriv (fun z => exp (Δ v*z)) (LogPlane.edge t) =
      exp (Δ v * LogPlane.edge t) * Δ v := by
    simpa only [mul_one] using (((hasDerivAt_id' (LogPlane.edge t)).const_mul (Δ v)).cexp).deriv
  rw [flux,h,mixed_velocity g hg p hj q y a hw ht,mixed_real g hg p hj q y a ht,
    slope,k.1,k.2,volumeZ,edge_eta n,Switching.power_real _ n]
  simp only [Split.boundary,Clock.flux]
  field_simp [ofReal_ne_zero.mpr n.ne]

end MWZ.BDOrderA
