module
public import MWZ.BDOrderATurnDefs
/-! Averaging at a *fixed* negative closing time. A finite shift of the
starting point of the Abel average has zero limit, since its weight
vanishes uniformly on compact subintervals of the positive half-line. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA.Native
open MWZ.Orders
open MWZ.Spectrum (pos0)
set_option maxHeartbeats 550000

def At (F : Cutoffs → ℂ) (b : ℝ) (x : ℂ) :=
  Twice pos0 atBot (fun e T => mean F e (T,b)) x

def pin (b : ℝ) (h : b<0) (w : Cutoffs) : Cutoffs := ⟨w.a,b,w.ha,h⟩

variable {F G : Cutoffs → ℂ} {x y b r : ℝ} {c d : ℂ}

lemma fixedMean (hb : b<0) (g : Stable G c)
    (k : ∀ w : Cutoffs, ∀ h : b<0, w.a≤b → G w = F (pin b h w))
     : At F b c := by
  obtain ⟨L,z,t⟩ := g.result.switchBeforeLate
  suffices l : ∀ᶠ r in future, At F b (L r) by
    obtain ⟨u,h⟩ := l.exists
    have e : c = L u := tendsto_nhds_unique z
      (tendsto_const_nhds.congr' (l.mono fun _ d => BDOrderBC.unique h d))
    exact e.symm ▸ h
  filter_upwards [t,Ioo_mem_nhdsLT hb] with r d hr
  obtain ⟨K,l,m⟩ := d
  let f := sampleAt G (-r)
  let J := fun e => ∫ x in -b..-r, weightAt e x * f x
  have s := neg_pos.mpr hr.2
  have y := neg_le_neg hr.1.le
  have i (x z : ℝ) (hx : -r ≤ x) (hz : -r ≤ z) :
      ContinuousOn f (uIcc x z) :=
    (g.reg _ s).mono (fun _ ht => (le_min hx hz).trans ht.1)
  have v := i (-b) (-r) y le_rfl
  have u : Tendsto J pos0 (𝓝 0) := by
    rw [show (0:ℂ) = ∫ t in -b..-r, (0:ℂ) by simp]
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ => ‖(t:ℂ)*f t‖)
    · exact .of_forall fun e => (intervalIntegrable_iff.mp
        (((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul v).intervalIntegrable)).1
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
      refine .of_forall fun t ht => ?_
      have b := s.trans_le (show -r ≤ t from (le_min y le_rfl).trans ht.1.le)
      rw [weightAt,show (e:ℂ)^2*t*exp (-(e:ℂ)*t)*f t =
        ((e:ℂ)^2*exp (-(e:ℂ)*t))*(t*f t) by ring,norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos he.1,norm_exp]
      apply (mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ he.1.le he.2.le)).trans
      simp only [Real.exp_le_one_iff,neg_mul,neg_re,← ofReal_mul,ofReal_re,Left.neg_nonpos_iff]
      exact mul_nonneg he.1.le b.le
    · exact (continuous_ofReal.continuousOn.mul v).norm.intervalIntegrable
    · refine .of_forall fun t _ => ?_
      have a : Continuous (fun e => weightAt e t * f t) := by unfold weightAt;fun_prop
      simpa [weightAt] using (a.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  refine ⟨fun e => K e + J e,by simpa only [add_zero] using l.add u,?_⟩
  filter_upwards [m] with e he
  apply (he.add_const (J e)).congr'
  filter_upwards [eventually_lt_atBot b] with T hT
  have w : Continuous (weightAt e) := by unfold weightAt;fun_prop
  have h (t : ℝ) (ht : -b ≤ t) : sampleAt F (-b) t = f t := by
    have ht' := (neg_pos.mpr hb).trans_le ht
    unfold f
    simp only [sampleAt,dite_eq_left (And.intro s ht'),
      dite_eq_left (And.intro (neg_pos.mpr hb) ht'),neg_neg]
    exact (k ⟨-t,r,neg_lt_zero.mpr ht',hr.2⟩ hb (neg_le.mp ht)).symm
  have ht := neg_le_neg hT.le
  have e' : (∫ x in -b..-T, weightAt e x * sampleAt F (-b) x) =
      ∫ x in -b..-T, weightAt e x * f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht] at hx
    exact congrArg (weightAt e x * ·) (h x hx.1)
  simp only [mean,h _ ht,e']
  rw [←intervalIntegral.integral_add_adjacent_intervals (f:=fun x => weightAt e x * f x) (μ:=volume)
    (w.continuousOn.mul v).intervalIntegrable
    (w.continuousOn.mul (i (-r) (-T) le_rfl (y.trans ht))).intervalIntegrable]
  unfold f J; ring

end MWZ.BDOrderA.Native
