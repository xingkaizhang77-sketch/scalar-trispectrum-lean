module
public import MWZ.CommonBCFinite
/-! Exact finite-cutoff contraction, and both charge orientations. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

lemma basic_int (p : Model) (hk : 0<k) (a : Bool) (hb : b<0) :
    IntervalIntegrable (InIn.density (pastMode p k a) (delta p k)) volume b 0 := by
  rw [past_mode]
  apply density_int (free_pair p (!a) hk).2.1 (Action.mu_pos p.principal).ne' (delta_reg p k) _ hb
  let R := forcing k (-p.l) p.m I (extNorm k)
  have q (b : Bool) : quad (External.both p k b - R) :=
    residual_quad (U:=Bulk.external k (Dyson.branchSign b) (Dyson.branch_sq b))
      (light_jet k (Dyson.branchSign b) (extNorm k) (Dyson.branch_sq b)) k (-p.l) p.m I _
  have j := (q true).sub (q false)
  simp only [Pi.sub_apply,sub_sub_sub_cancel_right] at j
  exact j

lemma basic_zero (p : Model) (hk : 0<k) (a : Bool) :
    Tendsto (tail p k a) future (𝓝 0) := by
  have d : (-1:ℝ)<0 := by norm_num
  have w := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0) (b₁ := (-1:ℝ))
    (b₂ := 0) (a := (0:ℝ)) (f := InIn.density (pastMode p k a) (delta p k)) (μ := volume)
    (measure_singleton 0) (by simpa [max_eq_right d.le] using basic_int p hk a d)).tendsto
  have t := (w.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT d))).neg
  rw [intervalIntegral.integral_same,neg_zero] at t
  exact t.congr (fun b => by rw [← intervalIntegral.integral_symm]; rfl)

theorem at_b (hp : Physical p P) (hi : 0<mag i) (a : Bool) (hx : x≤b) (hb : b<0) :
    Tendsto (fun T => Tilt.sampled (fun w => lineAt w p i false a x) (T,b))
      atBot (𝓝 (removed p P a (mag i) x - pref p * miss p (mag i) a b x)) :=
  finite_limit hp hi a hx hb (fun _ hc => basic_int p hi a hc) (basic_zero p hi a)

theorem centered_eq (hp : Physical p P) (ha : p.α≠0) (hi : 0<mag i)
    (a : Bool) (hx : x≤b) (hb : b<0) :
    centeredAt p i a b x = Triad.centered p a x (mag i) - correction p (mag i) a b x := by
  have h : pref p ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr ha) (ofReal_ne_zero.mpr p.scale_pos.ne')
  rw [centeredAt,finite,(at_b hp hi a hx hb).limUnder_eq,Triad.centered_eq hp a (hx.trans_lt hb) hi,
    measured,correction]
  rw [sub_right_comm,sub_div,sub_div,div_right_comm (pref p * _),mul_div_cancel_left₀ _ h]

def reversedAt (p : Model) (i : Vec) (a : Bool) (b x : ℝ) :=
  limUnder atBot (fun T => Tilt.sampled (fun w => lineAt w p i true a x) (T,b))

theorem reversed_limit (hp : Physical p P) (hi : 0<mag i) (a : Bool) (hx : x≤b) (hb : b<0) :
    Tendsto (fun T => Tilt.sampled (fun w => lineAt w p i true a x) (T,b))
      atBot (𝓝 (ExchangeBox.rawLimit p i a x - conj (pref p * miss p (mag i) (!a) b x))) := by
  have h : Tendsto (fun T => conj (Tilt.sampled (fun w => lineAt w p i false (!a) x) (T,b)))
      atBot (𝓝 (conj (removed p P (!a) (mag i) x - pref p * miss p (mag i) (!a) b x))) :=
    continuous_star.continuousAt.tendsto.comp (at_b hp hi (!a) hx hb)
  rw [map_sub] at h
  rw [(ExchangeBox.line_limit hp hi a (hx.trans_lt hb)).2]
  apply h.congr'
  filter_upwards [eventually_lt_atBot (0:ℝ)] with T ht
  simp only [Tilt.sampled,ht,hb,and_self,↓reduceDIte,line_flip,Bool.not_false,Bool.not_not]

theorem reversed_eq (hp : Physical p P) (hi : 0<mag i) (a : Bool) (hx : x≤b) (hb : b<0) :
    reversedAt p i a b x =
      ExchangeBox.rawLimit p i a x - conj (pref p * miss p (mag i) (!a) b x) :=
  (reversed_limit hp hi a hx hb).limUnder_eq

end MWZ.CommonBC
