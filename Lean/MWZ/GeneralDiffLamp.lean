module
public import MWZ.GeneralDiffRate
/-! Uniform light modes and vertices on the hard band, retaining the
actual angular factor at derivative vertices. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralDiff
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.ExchangeDiff
open MWZ.Window.Late (Band HardBand)

open MWZ.ExchangeGrade (Grade etaGrade)
variable {d D θ : ℝ} (h : Allowed θ θ) (hd : 0<d) (a : Bool)
  {i j : ℕ} (hi : i<4) (hj : j<4)

include hi hd in
lemma ext :
    Rate d D (fun K _ _ => extNorm (mag (K i))) (fun _ => 0) := by
  apply flat (by positivity : 0≤1/(2*d^3))
  intro K b
  have l := b.legal hd i hi
  simp only [extNorm,norm_div,norm_one,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos l,
    Complex.norm_ofNat]
  gcongr
  exact (b.1 _ hi).1

include hi hd in
lemma waveNumber :
    Rate d D (fun K _ _ => (mag (K i):ℂ)) (fun _ => 0) := by
  apply flat (C:=|D|) (abs_nonneg _)
  intro K b
  rw [norm_real,Real.norm_eq_abs,abs_of_pos (b.legal hd _ hi)]
  exact (b.1 _ hi).2.trans (le_abs_self _)

include hi hj hd in
lemma spatial :
    Rate d D (fun K _ _ => (scalar (K i) (K j):ℂ)) (fun _ => 0) := by
  apply flat (C:=D^2) (sq_nonneg _)
  intro K b
  have v : scalar (K i) (K j) ^ 2 ≤ scalar (K i) (K i) * scalar (K j) (K j) := by
    simpa [scalar,sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (K i) (K j)
  rw [← mag_square,← mag_square,← mul_pow] at v
  rw [norm_real,Real.norm_eq_abs]
  have q := (sq_le_sq.mp v)
  rw [abs_of_pos (mul_pos (b.legal hd _ hi) (b.legal hd _ hj))] at q
  rw [sq]
  exact q.trans (mul_le_mul (b.1 _ hi).2 (b.1 _ hj).2 (b.legal hd _ hj).le
    ((b.legal hd _ hi).le.trans (b.1 _ hi).2))

include h hd hi in
lemma lamp (l : Bool) :
    Rate d D (fun K => Pure.entry θ θ a (LogPlane.lamp a (K i) l))
      (fun K => Pure.energy θ (mag (K i))) := by
  let c := fun (K : Mom) (z : ℂ) => if l then (mag (K i):ℂ)^2 * eta z else
    1 + I*mag (K i)*(Dyson.branchSign a*eta z)
  have k : Rate d D (fun K => Pure.entry θ θ a (c K)) (fun _ => 0) := by
    have j := waveNumber (D:=D) hd hi
    cases l
    · exact (fixed (Grade.fixed _)).add (((fixed (Grade.fixed _)).prefix j).prefix
        ((fixed (Grade.fixed _)).prefix (fixed (ExchangeGrade.etaGrade a))))
    · simp only [c,ite_true,sq]
      exact (j.prefix j).prefix (fixed (ExchangeGrade.etaGrade a))
  have q : Rate d D (fun K => Pure.entry θ θ a
      (fun z => exp (-I*mag (K i)*Dyson.branchSign a*eta z)))
      (fun K => Pure.energy θ (mag (K i))) := by
    apply simple zero_le_one
    intro K b w _ t ht
    obtain ⟨l,u,r,_⟩ := range w h ht
    have n := neg_pos.mpr (ht.2.trans_lt w.hb)
    have j := mul_le_mul_of_nonneg_left (trig l (u.trans h.small)).1 n.le
    have z : 2/3*θ*(w.b-t) ≤ -t*Real.sin (tilt w θ θ t) := by linarith
    rw [Pure.entry,norm_exp,one_mul,Real.exp_le_exp,coordinates]
    cases a <;> simp [-Real.log_neg_eq_log,eta,Ray.onRay,Ray.point,Dyson.branchSign,
      mul_re,exp_im,Real.exp_log n,Pure.energy] <;>
      linarith [mul_le_mul_of_nonneg_left z (b.legal hd _ hi).le]
  exact k.prefix ((ext hd hi).prefix q)

include h hd hi hj in
lemma charged (p : Model) (q : Bool) (x : Option Bool) :
    Rate d D (fun K => Pure.entry θ θ a
      (fun z => interaction p z (.charged q x (K i) (K j)))) (fun _ => 0) := by
  cases x with
  | none => exact fixed (ExchangeGrade.phase h _ _ _ _)
  | some u =>
    apply (fixed (ExchangeGrade.phase h _ _ _ _)).prefix
    apply (fixed (ExchangeGrade.etaGrade a).sq.neg).prefix
    cases u
    · exact fixed (Grade.fixed _)
    · exact spatial hd hi hj

include h hd hi hj in
lemma pair (p : Model) (q : Bool) (x : Option Bool) :
    Rate d D (fun K => Pure.vertex θ θ a (LogPlane.pair p a 0 q (K i) (K j) x))
      (fun K => Pure.energy θ (mag (K i)) + Pure.energy θ (mag (K j))) := by
  have j : Grade (fun w t => (curve w θ θ).jac a t * ((eta ((curve w θ θ).z a t))^3)⁻¹) 0 :=
    Grade.flat (by norm_num : (0:ℝ)≤3) (fun _ _ _ ht => jac h a ht)
  have f := (fixed j).prefix ((fixed (ExchangeGrade.damp h a le_rfl)).prefix
    ((fixed (Grade.fixed (I*MWZ.sign a))).prefix (charged (D:=D) h hd a hi hj p q x)))
  have m := f.prefix (((fixed (Grade.fixed 2)).prefix (lamp h hd a hi (timeFlag x))).mul
    (lamp h hd a hj (timeFlag x)))
  unfold Pure.vertex
  simpa only [Pure.entry,LogPlane.pair,node,volumeTerm,mul_assoc] using m

include h hd hi in
lemma center (p : Model) :
    Rate d D (fun K => Pure.vertex θ θ a (LogPlane.center p a 0 (K i)))
      (fun K => Pure.energy θ (mag (K i))) := by
  unfold Pure.vertex
  simpa only [Pure.entry,LogPlane.center,node,mul_assoc] using
    (fixed (ExchangeGrade.source h a p .current le_rfl)).prefix (lamp (D:=D) h hd a hi true)

include h hd hi in
lemma mix (p : Model) (q y : Bool) :
    Rate d D (fun K => Pure.vertex θ θ a (LogPlane.mix p a 0 q (K i) y))
      (fun K => Pure.energy θ (mag (K i))) := by
  unfold Pure.vertex
  simpa only [Pure.entry,LogPlane.mix,node,mul_assoc] using
    (fixed (ExchangeGrade.source h a p (.mixing q y) le_rfl)).prefix (lamp (D:=D) h hd a hi y)

end MWZ.GeneralDiff
