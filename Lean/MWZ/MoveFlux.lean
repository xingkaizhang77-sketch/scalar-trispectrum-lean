module
public import MWZ.MoveSource
import all Clock.ContactSurface
import all MWZ.CutTurn
/-! The same left endpoint is used for both vertices, before any
averaging or endpoint limit. Each weighted branch is treated separately. -/
open Complex Filter MeasureTheory Set Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moving
open Clock.InIn MWZ.Window MWZ.Window.Split
variable (p : Model) {j : Vec} (hj : 0 < mag j) (q y : Bool) {v : ℝ}
    (hv : v^2 = p.m^2)

lemma ne (hv : v^2 = p.m^2) : v ≠ 0 := by
  intro h
  rw [h,zero_pow (by decide)] at hv
  exact pow_ne_zero 2 (Action.mu_pos p.principal).ne' hv.symm

lemma window_coeff (w : Cutoffs) {u du : Wave} (h : Free (mag j) (Δ v) u du) :
    coeff p (mag j) q y v u du (-w.a) w.b =
      (∫ x in w.a..w.b, density u (Split.source p (mag j) q y true) x) -
      (∫ x in w.a..w.b, density u (Split.source p (mag j) q y false) x) := by
  have a (b : Bool) := ((density_cont h (Split.regular p (mag j) q y b)).mono
    (negInterval w.ha w.hb)).intervalIntegrable (μ := volume)
  rw [coeff_eq p q y h (neg_pos.mpr w.ha) w.hb,neg_neg]
  exact intervalIntegral.integral_sub (a _) (a _)

include hv
lemma start_data (w : Cutoffs) :
    let V := asVacuum (vacuumAt p hj) hv
    let G := Split.hard w p hj q y
    let H := fun f g => coeff p (mag j) q y v f g (-w.a) w.b
    (G true).f w.a = V.v w.a * H V.u V.du ∧
    (G true).v w.a = V.dv w.a * H V.u V.du ∧
    (G false).f w.a = V.u w.a * H V.v V.dv ∧
    (G false).v w.a = V.du w.a * H V.v V.dv := by
  let V := asVacuum (vacuumAt p hj) hv
  have a := window_coeff p q y w V.free
  have b := window_coeff p q y w V.negative
  simp only [V] at a b
  dsimp only
  rw [a,b]
  simp only [Split.hard,ite_true,Bool.false_eq_true,ite_false,asVacuum,Vacuum.kernel,Window.solve,Bulk.forward,Bulk.backward,
    left,right,intervalIntegral.integral_same,Cutoffs.window,InIn.combine,density,
    neg_mul,neg_div,intervalIntegral.integral_neg,Vacuum.v,Vacuum.dv]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem past_branch (a : Bool) :
    Reads (fun w => boundary w p hj q y a v w.a) 0 := by
  let V := asVacuum (vacuumAt p hj) hv
  have hn := ne p hv
  cases a
  · have u := (read_moving (moving_coeff p q y V.negative V.negData hn)
      V.free V.posData hj (by norm_num) hn).scale (extNorm (mag j))
    rw [mul_zero] at u
    convert u using 1
    ext w : 1
    obtain ⟨_,_,a,b⟩ := start_data p hj q y hv w
    have z := Initial.flux_eq (m := v) (mag j) 1 (by norm_num) V.u V.du
      (Split.hard w p hj q y false).f (Split.hard w p hj q y false).v (extNorm (mag j))
      _ w.ha a b
    simp only [ofReal_one] at z
    change flux _ _ (external (mag j) 1 (by norm_num)).f (external (mag j) 1 (by norm_num)).v
      _ _ _ = extNorm (mag j) * sample _ _ _ _ _ _ _
    rw [show (external (mag j) 1 (by norm_num)) = light (mag j) 1 (extNorm (mag j)) (by norm_num) from rfl,z]
    simp only [sample,V,mul_assoc]
  · have u := (read_moving (moving_coeff p q y V.free V.posData hn)
      V.negative V.negData hj (by norm_num) hn).scale (extNorm (mag j))
    rw [mul_zero] at u
    convert u using 1
    ext w : 1
    obtain ⟨a,b,_,_⟩ := start_data p hj q y hv w
    have z := Initial.flux_eq (m := v) (mag j) (-1) (by norm_num) V.v V.dv
      (Split.hard w p hj q y true).f (Split.hard w p hj q y true).v (extNorm (mag j))
      _ w.ha a b
    simp only [ofReal_neg,ofReal_one] at z
    change flux _ _ (external (mag j) (-1) (by norm_num)).f (external (mag j) (-1) (by norm_num)).v
      _ _ _ = extNorm (mag j) * sample _ _ _ _ _ _ _
    rw [show (external (mag j) (-1) (by norm_num)) = light (mag j) (-1) (extNorm (mag j)) (by norm_num) from rfl,z]
    simp only [sample,V,mul_assoc]

theorem past_edge (a : Bool) :
    Reads (fun w => localEdge w p hj q y a v w.a) 0 := by
  let r := mag j
  let l := Split.freq p q
  let U := Dyson.leg r a
  have h := light_data r (Dyson.branchSign a) (Dyson.branch_sq a)
  have k := past_zero l v (add_pos hj hj) (Dyson.branch_sq a) (h.prod h).field
  have z := (past_branch p hj q y hv a).add
    (k.scale (if y then srcCoef p q y/2 else 0))
  simp only [mul_zero,add_zero] at z
  convert z using 1
  ext w : 1
  cases y <;> simp only [localEdge,ite_true,ite_false,Bool.false_eq_true,SK.endpoint,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,l,Dyson.leg,r,zero_mul]

theorem past_pair (A B : ℂ) :
    Reads (fun w => A * localEdge w p hj q y true v w.a -
      B * localEdge w p hj q y false v w.a) 0 := by
  have z (a : Bool) (k : ℂ) := (past_edge p hj q y hv a).scale k
  simp only [mul_zero] at z
  exact sub_zero_read (z true A) (z false B)

theorem future_pair :
    Reads (fun w => localEdge w p hj q y true v w.b -
      localEdge w p hj q y false v w.b) 0 := by
  have z := CommonLate.edge_zero (asVacuum (vacuumAt p hj) hv) (ne p hv)
    (source_ok p (mag j) q y true) (source_ok p (mag j) q y false)
  have t := future_read _ (contact_decay (Split.freq p q) (mag j) v)
  have u := z.add (t.scale (if y then srcCoef p q y/2 else 0))
  rw [mul_zero,add_zero] at u
  convert u using 1
  ext w : 1
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← at_turn p hj q y hv]
  cases y <;> simp only [localEdge,ite_true,ite_false,Bool.false_eq_true] <;> ring

theorem moving_ends (A B C : ℂ) :
    Reads (fun w =>
      C * (localEdge w p hj q y true v w.b - localEdge w p hj q y false v w.b) -
      (A * localEdge w p hj q y true v w.a - B * localEdge w p hj q y false v w.a)) 0 := by
  have z := (future_pair p hj q y hv).scale C
  rw [mul_zero] at z
  exact sub_zero_read z (past_pair p hj q y hv A B)
end MWZ.Moving
