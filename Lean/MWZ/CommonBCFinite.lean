module
public import MWZ.CommonBCBase
/-! Exact dependence of the SK contraction on its observation time. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

lemma delta_split (p : Model) (hk : 0<k) (a : Bool) {c : ℝ} (hb : b<0) (hc : c<0)
    (u : IntervalIntegrable (InIn.density (pastMode p k a) (delta p k)) volume c 0) :
    tail p k a b - tail p k a c =
      (∫ t in b..c, InIn.density (pastMode p k a) (both p k true) t) -
      (∫ t in b..c, InIn.density (pastMode p k a) (both p k false) t) := by
  have h := (free_pair p (!a) hk).2.1
  have j (d : Bool) : IntervalIntegrable (InIn.density (pastMode p k a) (both p k d)) volume b c := by
    rw [past_mode]
    exact ((density_cont h (source_reg _ _ _ _)).mono (negInterval hb hc)).intervalIntegrable
  have l : IntervalIntegrable (InIn.density (pastMode p k a) (delta p k)) volume b c := by
    rw [past_mode]
    exact ((density_cont h (delta_reg p k)).mono (negInterval hb hc)).intervalIntegrable
  rw [tail,tail,← intervalIntegral.integral_add_adjacent_intervals l u,add_sub_cancel_right,
    ← intervalIntegral.integral_sub (j true) (j false)]
  congr 1
  ext t : 1
  simp [InIn.density,delta,mul_sub,sub_div]

lemma change_surface (p : Model) (hi : 0<mag i) (a : Bool)
    {T c : ℝ} (hT : T≤x) (x₁ : x≤b) (x₂ : x≤c) (hb : b<0) (hc : c<0)
    (u : IntervalIntegrable (InIn.density (pastMode p (mag i) a) (delta p (mag i))) volume c 0) :
    let L := fun w => lineAt w p i false a x
    Tilt.sampled L (T,b) =
      Tilt.sampled L (T,c) - pref p * (miss p (mag i) a b x - miss p (mag i) a c x) := by
  have hx := x₁.trans_lt hb
  have ht := hT.trans_lt hx
  let V := (Split.vacuumAt p hi).kernel
  have m {r : ℝ} (d : Bool) (hr : r<0) :
      (∫ t in r..c, InIn.density (pastMode p (mag i) a) (both p (mag i) d) t) =
        (∫ t in r..b, InIn.density (pastMode p (mag i) a) (both p (mag i) d) t) +
        (∫ t in b..c, InIn.density (pastMode p (mag i) a) (both p (mag i) d) t) := by
    rw [past_mode]
    have h := density_cont (free_pair p (!a) hi).2.1
      (show Reg (both p (mag i) d) from source_reg _ _ _ _)
    exact (intervalIntegral.integral_add_adjacent_intervals
      (h.mono (negInterval hr hb)).intervalIntegrable (h.mono (negInterval hb hc)).intervalIntegrable).symm
  dsimp only
  rw [Tilt.sampled,Tilt.sampled,dite_eq_left (show T<0∧b<0 from ⟨ht,hb⟩),
    dite_eq_left (show T<0∧c<0 from ⟨ht,hc⟩),External.ordered _ p hi a ⟨hT,x₁⟩,
    External.ordered _ p hi a ⟨hT,x₂⟩,miss,miss,← mul_sub (rightMode p a (mag i) x),delta_split p hi a hb hc u]
  cases a
  · change pref p * SoftRetarded.minus V T b _ _ x = pref p * SoftRetarded.minus V T c _ _ x -
      pref p * (V.u x * _)
    change ∀ {r : ℝ} (d : Bool), r<0 →
      (∫ t in r..c, InIn.density V.v (both p (mag i) d) t) =
        (∫ t in r..b, InIn.density V.v (both p (mag i) d) t) +
        (∫ t in b..c, InIn.density V.v (both p (mag i) d) t) at m
    rw [SoftRetarded.minus,SoftRetarded.minus,m true ht,m false hx,show pastMode p (mag i) false=V.v by rfl]
    ring
  change pref p * SoftRetarded.plus V T b _ _ x = pref p * SoftRetarded.plus V T c _ _ x -
    pref p * (V.v x * _)
  change ∀ {r : ℝ} (d : Bool), r<0 →
      (∫ t in r..c, InIn.density V.u (both p (mag i) d) t) =
        (∫ t in r..b, InIn.density V.u (both p (mag i) d) t) +
        (∫ t in b..c, InIn.density V.u (both p (mag i) d) t) at m
  rw [SoftRetarded.plus,SoftRetarded.plus,m true hx,m false ht,show pastMode p (mag i) true=V.u by rfl]
  ring

theorem finite_limit (hp : Physical p P) (hi : 0<mag i) (a : Bool) (hx : x≤b) (hb : b<0)
    (j : ∀ c : ℝ, c<0 → IntervalIntegrable (InIn.density (pastMode p (mag i) a)
      (delta p (mag i))) volume c 0)
    (l : Tendsto (tail p (mag i) a) future (𝓝 0)) :
    Tendsto (fun T => Tilt.sampled (fun w => lineAt w p i false a x) (T,b))
      atBot (𝓝 (removed p P a (mag i) x - pref p * miss p (mag i) a b x)) := by
  have d : Tendsto (fun T : ℝ => T⁻¹) atBot future :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atBot_zero,
      (eventually_lt_atBot (0:ℝ)).mono fun _ h => by
        change _⁻¹ < (0:ℝ)
        rw [← one_div]; exact div_neg_of_pos_of_neg one_pos h⟩
  have e := (Orders.to_window (hp.actual i hi a x (hx.trans_lt hb))).comp (tendsto_id.prodMk d)
  have k : Tendsto (fun T : ℝ => miss p (mag i) a T⁻¹ x) atBot (𝓝 0) := by
    simpa only [miss,Function.comp_def,mul_zero] using
      (l.comp d).const_mul (rightMode p a (mag i) x)
  have u := e.sub ((k.const_sub (miss p (mag i) a b x)).const_mul (pref p))
  rw [sub_zero] at u
  apply u.congr'
  filter_upwards [eventually_le_atBot x,d.eventually (Ioo_mem_nhdsLT (hx.trans_lt hb))] with T h r
  exact (change_surface p hi a h hx r.1.le hb r.2 (j _ r.2)).symm

end MWZ.CommonBC
