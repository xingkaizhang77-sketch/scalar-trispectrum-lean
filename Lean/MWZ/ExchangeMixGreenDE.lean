module
public import MWZ.ExchangeMixGreenDefs

/-! Evolution equation of the actual hard response after removing
its two time cutoffs, on both contour branches. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.Window.Split MWZ.External MWZ.Spectrum MWZ.Triad
open Clock.Bulk.SoftRetarded
open MWZ.ExchangeAbel (Equation finiteLine unit_equation)

variable {p : Model} {P : Bool → Wave} {R v t : ℝ}
  (hp : Physical p P) (ha : p.α ≠ 0) (hR : 0<R) (hv : v^2=p.m^2)

include hp ha hR in
lemma ordered_hard (b : Bool) (ht : t<0) :
    Tendsto (fun w => finiteLine (BD.Schlafli.vacuum hR (Action.mu_pos p.principal).ne').kernel
      (External.both p R) w b t) endFilter (𝓝 (rescale R p.l (P b) t)) := by
  have a : Tendsto Cutoffs.a endFilter atBot := tendsto_iff_comap.mpr inf_le_left
  have d : Tendsto Cutoffs.b endFilter future := tendsto_iff_comap.mpr inf_le_right
  have H : 0 < mag (ray R) := by rw [radial hR];exact hR
  have n : pref p ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr ha) (ofReal_ne_zero.mpr p.scale_pos.ne')
  have j := (hp.actual (ray R) H b t ht).div_const (pref p)
  rw [radial hR,mul_div_cancel_left₀ _ n] at j
  apply j.congr'
  filter_upwards [a.eventually (eventually_le_atBot t),d.eventually (Ioo_mem_nhdsLT ht)] with w x y
  rw [ordered w p H b ⟨x,y.1.le⟩,mul_div_cancel_left₀ _ n]
  simp only [orderedAt,vacuumAt]
  generalize hq : mag (ray R) = q at H ⊢
  rw [radial hR] at hq
  subst q
  rfl

include ha in
lemma source_flip (R : ℝ) (a : Bool) (ht : t<0) :
    conj (External.both p R (!a) t) = ExchangeSqueezed.source p R a t := by
  have z : conj (Bulk.power (ix (-p.l)) t) = Bulk.power (ix p.l) t := by
    have eq : ix p.l = conj (ix (-p.l)) := by simp [ix]
    rw [Bulk.power,Bulk.power,eq,cpow_conj _ _
      (by rw [arg_ofReal_of_nonneg (neg_nonneg.mpr ht.le)];exact Real.pi_ne_zero.symm),conj_ofReal]
  have b : conj (χ 1 p.l p.m) = Attach.bg p := by
    simp only [χ,Attach.bg,Model.BG,map_div₀,ofReal_one,map_one,conj_ofReal]
    field_simp [ofReal_ne_zero.mpr ha]
  have y : conj (Dyson.branchSign (!a)) = - Dyson.branchSign a := by
    cases a <;> simp [Dyson.branchSign]
  simp only [External.both,SoftRetarded.total,SoftRetarded.source,ExchangeSqueezed.source,vel,Dyson.leg,
    Bulk.external,light,plane,extNorm,map_mul,map_add,map_sub,map_div₀,map_pow,map_neg,
    map_one,map_ofNat,conj_I,conj_ofReal,← exp_conj,z,b,y,Attach.d,ofReal_sub,ofReal_one,
    neg_mul,mul_neg,neg_neg]
  ring

include hp ha hR hv in
theorem mixed_DE (a : Bool) :
    ∃ V, Equation R (Δ v) (G p P R a) V (ExchangeSqueezed.source p R a) := by
  obtain ⟨V,d⟩ := unit_equation (BD.Schlafli.vacuum hR (Action.mu_pos p.principal).ne').kernel
    (External.both p R) (fun _ => source_reg _ _ _ _) (!a)
    (U:=rescale R p.l (P (!a))) (fun _ ht => ordered_hard hp ha hR (!a) ht)
  refine ⟨fun t => conj (V t),fun t ht => (d.first t ht).star,?_⟩
  intro t ht
  apply (d.second _ ht).star.congr_deriv
  have m : conj (Δ p.m*(3-Δ p.m)) = Δ v*(3-Δ v) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with rfl|rfl <;> simp [Δ,ix,map_ofNat]; ring
  have k : conj (potential R (Δ p.m) t) = potential R (Δ v) t := by
    rw [potential,map_add,m,map_pow,map_mul,conj_ofReal,conj_ofReal]; rfl
  change conj ((External.both p R (!a) t + 2*t*V t -
    potential R (Δ p.m) t * rescale R p.l (P (!a)) t)/(t:ℂ)^2) = _
  rw [map_div₀,map_sub,map_add,source_flip ha R a ht,map_mul,map_mul,map_ofNat,
    conj_ofReal,map_mul,k,map_pow,conj_ofReal]
  rfl

end MWZ.ExchangeSqueezed
