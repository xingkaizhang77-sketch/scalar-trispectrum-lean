module
public import MWZ.CommonTransportRule
public import MWZ.CommonOuterJoin
/-! The singular outer primitive must be retained until both
SK signs have been added. All four endpoint orders give the same
offset including the finite corner. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonTransport
open MWZ.Spectrum MWZ.BDOrderBC MWZ.Orders
variable {a : Bool} {r b t : ℝ} {W : Wave} {F G : Kernel}
set_option maxHeartbeats 1500000

open MWZ.CommonOuter
open MWZ.CommonBC (mainTail)
open MWZ.Window MWZ.External
variable {p : Model} {k : ℝ} {N : ℂ} {L : Bool → Wave}

def defect (p : Model) (k : ℝ) (L : Bool → Wave) (a : Bool) : Orders.Field := fun e w =>
  (∫ t in w.1..w.2, CommonOuter.outer p a k e (L a) t) * CommonBC.tail p k a w.2

theorem single (hk : 0<k) (i : ∀ e : ℝ, 0<e → Good p a k e (L a) N)
    (l : Admits a r (L a)) (n : r<0) :
    Proven (fun e w => defect p k L a e w - mainOuter p k a N w.2 * mainTail p k a w.2) 0 := by
  let R := CommonOuter.ref p a k N
  let U := fun e => CommonOuter.outer p a k e (L a)
  let P := mainOuter p k a N
  have q (e : ℝ) (he : 0<e) : IntegrableOn (U e - R) (Iio 0) := i e he
  have v : Test U := by
    apply Test.of_corrected (R:=fun x => -R x)
    · intro e t _
      simp only [U,CommonOuter.outer,damp_zero,one_mul];ring
    · intro e he
      simpa only [Pi.sub_apply,sub_eq_add_neg] using (show IntegrableOn
        (fun t => U e t - R t) (Iio 0) from q e he)
    · intro T t hT ht
      have d := ref_int p a N hk (max_lt hT ht)
      apply IntervalIntegrable.neg
      exact intervalIntegrable_iff.mpr (d.mono_set (fun _ x => x.2))
  have j (e) (he : 0<e) :
      Tendsto (Orders.integral (U e) (fun t => -P t)) Tilt.ends
        (𝓝 (∫ t in Iio (0:ℝ), (U e - R) t)) := by
    have z := (plain_ends (q e he)).joint.sub ((vanishes p k a N).comp tendsto_fst)
    rw [sub_zero] at z
    apply z.congr'
    filter_upwards [Tilt.allowed_ends] with w hw
    have r : IntervalIntegrable R volume w.1 w.2 := intervalIntegrable_iff.mpr
      ((ref_int p a N hk (max_lt hw.1 hw.2)).mono_set (fun _ u => u.2))
    have y := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=P)
      (fun t ht => deriv p a N hk (ht.2.trans_lt (max_lt hw.1 hw.2))) r
    simp only [Pi.sub_apply,Function.comp_apply,Orders.integral]
    rw [intervalIntegral.integral_sub (v.localInt e he _ _ hw.1 hw.2) r,y]
    simp only [P];abel
  have w := (l.mul (show Admits a 0 (ExchangeCharged.rightMode p a k) from
    ⟨_,BDOrderBC.small_mode p a hk⟩)).div_time 4
  have m := w.lift.switched (by simpa using n) (show (-1/2:ℝ)<0 by norm_num)
  obtain ⟨_,t⟩ := anchored v j (show (-1/2:ℝ) ∈ Ioo (-1:ℝ) 0 by constructor <;> norm_num)
    (by
      convert m using 1
      funext e T
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [U,CommonOuter.outer]
      ring)
  have g := t.mul (Orders.Closing (vanish_tail p a hk))
  rw [mul_zero] at g
  have u := (CommonBC.tail_expansion p hk a).zero_mul_isBoundedUnder_le
    ((Asymptotics.isBigO_one_iff ℝ).mp (bounded_primitive p k a N))
  have y := g.add (Orders.Closing u)
  rw [add_zero] at y
  apply y.congr
  intro e he T b hT h hb
  have nz : (↑(-b):ℂ)^(3/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (neg_pos.mpr hb).ne'))
  simp only [Orders.integral,P,defect,U,Bulk.power]
  rw [mul_comm (mainOuter _ _ _ _ b) (_ ^ _),← mul_assoc (_ / _),div_mul_cancel₀ _ nz]
  ring

end MWZ.CommonTransport
