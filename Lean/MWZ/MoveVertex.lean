module
public import MWZ.MoveContact
public import MWZ.CutFinite
open Complex MeasureTheory Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Moving
open MWZ.Window MWZ.Window.Split
variable (p : Model) (k : ℝ) (q a : Bool) (v : ℝ)
def ct (r w : ℝ) (c : Cutoffs) :=
  extNorm r^2 * ((↑(-c.b:ℝ):ℂ)^s w/s w)
def size (r w : ℝ) :=
  extNorm r^2*(2*(r:ℂ))^(-s w)
def phase (a : Bool) := I*MWZ.sign a
lemma iphase : branch (phase a) := by cases a <;> simp [phase,MWZ.sign,branch]

lemma contact_fp (c : Cutoffs) :
    contact c p k q a v + ct k (freq p q+v) c =
    extNorm k^2 * monoFP (freq p q+v) (phase a * (2*(k:ℂ))) c := by
  rw [monoFP,fp,mul_add,ct]
  congr 1
  simp only [Split.contact,Bulk.Window.avg,Cutoffs.window]
  rw [← intervalIntegral.integral_const_mul]
  conv_lhs => rw [← neg_neg c.a, ← neg_neg c.b, ← intervalIntegral.integral_comp_neg]
  apply intervalIntegral.integral_congr
  intro x hx
  have xp : 0 < x := lt_of_lt_of_le (lt_min (neg_pos.mpr c.hb) (neg_pos.mpr c.ha)) hx.1
  have hx' := Ray.power_eq (freq p q) v (neg_neg_of_pos xp)
  rw [neg_neg] at hx'
  have e : exp (-(phase a * (2*(k:ℂ)) * x)) =
      exp (-I*k*Dyson.branchSign a*↑(-x:ℝ))^2 := by
    rw [sq,← Complex.exp_add]
    congr 1
    cases a <;> simp [phase,MWZ.sign,Dyson.branchSign] <;> ring
  have h : Dyson.branchSign a = - MWZ.sign a := by cases a <;> simp [Dyson.branchSign,MWZ.sign]
  simp only [rhs,Pi.mul_apply,InIn.vertex,InIn.M,leg,Dyson.leg,Bulk.external,light,plane]
  rw [hx',e]
  simp only [h,phase,ofReal_neg]
  ring

theorem read_contact (hk : 0 < k) :
    Reads (fun c => contact c p k q a v + ct k (freq p q+v) c)
      (size k (freq p q+v)*value (freq p q+v) (1/4) 0 (phase a)) := by
  obtain ⟨_,_,_,re,im⟩ := Ray.direction (iphase a) 0
  have e := (read_mono (freq p q+v) (phase a*(2*(k:ℂ)))
    (by simp [re]) (by simp [im,hk.ne'])).scale (extNorm k^2)
  have hp : phase a ≠ 0 := ne_of_apply_ne Complex.im (by simpa using im)
  rw [show 2*(k:ℂ) = ↑(2*k:ℝ) by push_cast;rfl,InIn.value,Ray.sep hp (by positivity)] at e
  simp only [ofReal_mul,ofReal_ofNat] at e
  have h := reads_window (G := fun c => contact c p k q a v + ct k (freq p q+v) c)
    e (fun c _ => contact_fp p k q a v c)
  convert h using 1
  unfold size InIn.value
  ring
end MWZ.Moving
