module
public import MWZ.CommonTransportDirect
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonTransport
open MWZ.Spectrum MWZ.BDOrderBC MWZ.Orders
variable {a : Bool} {r b t : ℝ} {W : Wave} {F G : Kernel}
set_option maxHeartbeats 1500000

open MWZ.Window MWZ.External MWZ.CommonOuter
open MWZ.CommonBC (centeredAt centered_eq miss mainTail)
variable {p : Model} {k : ℝ} {N : ℂ} {L : Bool → Wave}


def Loss (R S : Orders.Field) (c : ℂ) := Proven (fun e w => R e w - S e w) c
variable {H J X Y : Orders.Field} {c d : ℂ}
theorem Loss.add (h : Loss H J c) (l : Loss X Y d) :
    Loss (fun e w => H e w+X e w) (fun e w => J e w+Y e w) (c+d) := by
  apply (Proven.add h l).congr
  intro _ _ _ _ _ _ _; ring
theorem Loss.scale (h : Loss H J c) (s : ℂ) :
    Loss (fun e w => s*H e w) (fun e w => s*J e w) (s*c) := by
  apply (Proven.scale h s).congr
  intro _ _ _ _ _ _ _; ring
theorem Loss.use (h : Loss H J c) (l : Proven H d) : Proven J (d-c) :=
  (l.sub h).congr (by intro e _ T b _ _ _; simp)

theorem of_vanish {A : ℝ → ℝ → Wave} {W : ℝ → Wave}
    (s : ∀ e : ℝ, 0<e → CommonBC.Stable (A e) (W e))
    (v : Vanish (fun e b x => W e x - A e b x)) :
    Loss (fun e w => ∫ t in w.1..w.2, W e t) (CommonOuter.cut A) 0 := by
  apply v.result.2.congr
  intro e he T b hT h hb
  have m : Live A := fun e he _ h => (s e he).inner _ h
  exact intervalIntegral.integral_sub (Orders.local_of (s e he).full T b (hT.trans neg_one_lt_zero) hb)
    (m.int he hb (hT.trans h).le)

variable {P : Bool → Wave} {U : ℝ → Wave} {i : Vec}
theorem all_loss (hp : Physical p P) (ha : p.α≠0) (hi : 0<mag i)
    (h : ∀ e : ℝ, 0<e → ∀ a, Good p a (mag i) e (L a) N)
    (l : ∀ a, ∃ r, Admits a r (L a) ∧ r<0)
    (reg : ∀ e, Bulk.Reg (U e))
    (eq : ∀ e x, x<0 → U e x = ∑ a : Bool, damping e (-x)*L a x *
      Triad.centered p a x (mag i) / (x:ℂ)^4) :
    Loss (fun e => ExchangeDirect.subtract p (U e) N (mag i)) (shared p i L N)
      (adjust p (mag i) N) := by
  have both (a : Bool) := single (L:=L) hi (fun e he => h e he a)
    (l a).choose_spec.1 (l a).choose_spec.2
  have z := (((both true).add (both false)).add (Orders.fixed (N * residueOuter p))).scale
    ((softScale p (mag i))⁻¹)
  rw [zero_add,zero_add,mul_comm ((softScale p (mag i))⁻¹) (N * residueOuter p),← div_eq_mul_inv] at z
  apply z.congr
  intro e he T b hT' hb' hb
  have hT := (hT'.trans hb').le
  have j (a : Bool) : IntegrableOn (outer p a (mag i) e (L a)) (Iic b) := by
    have g := h e he a
    unfold Good at g
    simpa only [sub_add_cancel] using (g.mono_set (Iic_subset_Iio.mpr hb)).add (ref_int p a N hi hb)
  let A (a : Bool) (x : ℝ) := outer p a (mag i) e (L a) x * CommonBC.tail p (mag i) a b / softScale p (mag i)
  have m (a : Bool) : IntegrableOn (A a) (Iic b) :=
    ((j a).mul_const _).div_const _
  have r := ((reg e).mono (show uIcc T b ⊆ Iio 0 by
    rw [uIcc_of_le hT];exact fun _ ht => ht.2.trans_lt hb)).intervalIntegrable (μ:=volume)
  have y : IntervalIntegrable (A true + A false) volume T b := by
    apply intervalIntegrable_iff.mpr
    rw [uIoc_of_le hT]
    exact ((m true).add (m false)).mono_set Ioc_subset_Iic_self
  simp only [shared,ExchangeDirect.subtract,add_sub_add_right_eq_sub]
  have w : (∫ x in T..b, ∑ a : Bool, damping e (-x) * L a x * centeredAt p i a b x / (x:ℂ)^4) =
      ∫ x in T..b, U e x - (A true + A false) x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hT] at hx
    dsimp only
    rw [eq e x (hx.2.trans_lt hb)]
    simp only [Fintype.sum_bool,centered_eq hp ha hi _ hx.2 hb,CommonBC.correction,miss,A,Pi.add_apply,CommonOuter.outer]
    ring
  rw [w,intervalIntegral.integral_sub r y,sub_sub_cancel]

  rw [← CommonOuter.product p (mag i) N hb]
  simp only [Pi.add_apply,Fintype.sum_bool]
  have rA (a : Bool) : IntervalIntegrable (A a) volume T b := by
    apply intervalIntegrable_iff.mpr
    rw [uIoc_of_le hT]
    exact (m a).mono_set Ioc_subset_Iic_self
  rw [intervalIntegral.integral_add (rA true) (rA false)]
  simp only [A,defect,intervalIntegral.integral_div,intervalIntegral.integral_mul_const]
  ring
end MWZ.CommonTransport
