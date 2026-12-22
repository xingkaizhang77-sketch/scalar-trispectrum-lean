module
public import MWZ.CommonOuterLimit
public import MWZ.CommonBCStable
/-! A change of the observation surface compares regulated integrals
on the same finite outer interval, including the original counterterm. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonOuter
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded MWZ.ExchangeCharged MWZ.CommonBC MWZ.FiniteCollapsed
set_option maxHeartbeats 1000000
variable {p : Model} {a : Bool} {k e t b x : ℝ} {U V Y : Wave} {N : ℂ}

open MWZ.Orders (Field Twice Three)
def Change (F G : Orders.Field) (d : ℂ) : Prop :=
  ∀ e : ℝ, 0<e → Twice future atBot (fun b T => F e (T,b) - G e (T,b)) d

variable {F G H J : Orders.Field} {d u : ℂ}

theorem Change.apply (h : Change F G d) (v : Orders.Proven F u) :
    Three pos0 future atBot (fun e b T => G e (T,b)) (u-d) := by
  have m : Three pos0 future atBot (fun e b T => F e (T,b)-G e (T,b)) d :=
    ⟨fun _ => d,tendsto_const_nhds,(show ∀ᶠ e in pos0,0<e from self_mem_nhdsWithin).mono h⟩
  simpa only [sub_sub_cancel] using v.pastFirst.bin m (h:=(· - ·)) (by fun_prop)

theorem Change.add (h : Change F G d) (l : Change H J u) :
    Change (fun e w => F e w + H e w) (fun e w => G e w + J e w) (d+u) := by
  intro e he
  obtain ⟨_,r,s⟩ := h e he
  obtain ⟨_,m,n⟩ := l e he
  refine ⟨_,r.add m,?_⟩
  filter_upwards [s,n] with b i j
  exact (i.add j).congr fun T => by ring

theorem Change.scale (h : Change F G d) (c : ℂ) :
    Change (fun e w => c*F e w) (fun e w => c*G e w) (c*d) := by
  intro e he
  obtain ⟨_,r,s⟩ := h e he
  refine ⟨_,r.const_mul c,?_⟩
  filter_upwards [s] with b i
  exact (i.const_mul c).congr fun T => by ring

def cut (U : ℝ → ℝ → Wave) : Orders.Field :=
  fun e w => ∫ t in w.1..w.2, U e w.2 t

theorem change_stable {A : ℝ → ℝ → Wave} {W : ℝ → Wave}
    (h : ∀ e : ℝ, 0<e → Stable (A e) (W e)) :
    Change (fun e w => ∫ t in w.1..w.2, W e t) (cut A) 0 := by
  intro e he
  have m := (h e he).both
  obtain ⟨_,r,s⟩ := (Stable.cut (h e he).full).both
  obtain ⟨_,l,n⟩ := m
  have t := r.sub l
  rw [sub_self] at t
  exact ⟨_,t,(s.and n).mono fun _ w => w.1.sub w.2⟩

def shared (p : Model) (i : Vec) (L : Bool → Wave) (N : ℂ) : Orders.Field :=
  fun e w => ExchangeDirect.subtract p
    (fun x => ∑ a : Bool, damping e (-x) * L a x * centeredAt p i a w.2 x / (x:ℂ)^4)
    N (mag i) w

variable {P : Bool → Wave} {L : Bool → Wave} {W : ℝ → Wave} {i : Vec}
theorem compare (hp : Physical p P) (ha : p.α≠0) (hi : 0<mag i)
    (h : ∀ e : ℝ, 0<e → ∀ a, Good p a (mag i) e (L a) N)
    (reg : ∀ e, Bulk.Reg (W e))
    (eq : ∀ e x, x<0 → W e x = ∑ a : Bool, damping e (-x)*L a x *
      Triad.centered p a x (mag i) / (x:ℂ)^4) :
    Change (fun e => ExchangeDirect.subtract p (W e) N (mag i)) (shared p i L N)
      (adjust p (mag i) N) := by
  intro e he
  refine ⟨_,limit (h e he) hi,?_⟩
  filter_upwards [Orders.negTop] with b hb
  have j (a : Bool) : IntegrableOn (outer p a (mag i) e (L a)) (Iic b) := by
    have g := h e he a
    unfold Good at g
    simpa only [sub_add_cancel] using (g.mono_set (Iic_subset_Iio.mpr hb)).add (ref_int p a N hi hb)
  let A (a : Bool) (x : ℝ) := outer p a (mag i) e (L a) x * CommonBC.tail p (mag i) a b / softScale p (mag i)
  have m (a : Bool) : IntegrableOn (A a) (Iic b) :=
    ((j a).mul_const _).div_const _
  have t := intervalIntegral_tendsto_integral_Iic b ((m true).add (m false)) (tendsto_id (x:=atBot))
  have val : (∫ x in Iic b, (A true + A false) x) = missing p (mag i) e L b := by
    simp only [Pi.add_apply]
    rw [integral_add (m true) (m false)]
    simp only [A,missing,Fintype.sum_bool,integral_div,integral_mul_const,add_div]
  rw [val] at t
  apply t.congr'
  filter_upwards [eventually_le_atBot b] with T hT
  have r := ((reg e).mono (show uIcc T b ⊆ Iio 0 by
    rw [uIcc_of_le hT];exact fun _ ht => ht.2.trans_lt hb)).intervalIntegrable (μ:=volume)
  have y : IntervalIntegrable (A true + A false) volume T b := by
    apply intervalIntegrable_iff.mpr
    rw [uIoc_of_le hT]
    exact ((m true).add (m false)).mono_set Ioc_subset_Iic_self
  simp only [shared,ExchangeDirect.subtract,add_sub_add_right_eq_sub]
  have w : (∫ x in T..b, ∑ a : Bool, damping e (-x) * L a x * centeredAt p i a b x / (x:ℂ)^4) =
      ∫ x in T..b, W e x - (A true + A false) x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hT] at hx
    dsimp only
    rw [eq e x (hx.2.trans_lt hb)]
    simp only [Fintype.sum_bool,centered_eq hp ha hi _ hx.2 hb,CommonBC.correction,miss,A,Pi.add_apply,outer]
    ring
  rw [w,intervalIntegral.integral_sub r y,sub_sub_cancel]
  rfl
end MWZ.CommonOuter
