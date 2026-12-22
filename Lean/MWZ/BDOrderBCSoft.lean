module
public import MWZ.BDOrderBCGreen
/-! No damping on the physical soft-mixing convolution. The apparent
arc at infinity vanishes even for the derivative source. The coefficient
of the homogeneous solution is fixed with both SK branches and the same
upper cutoff. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.ExchangeCharged MWZ.External SoftRetarded
variable {p : Model} {P : Bool → Wave} {k t : ℝ} {i : Vec}
lemma soft_edge (p : Model) (hi : 0<mag i) (a : Bool)
    (w : Cutoffs) (ht : t ∈ Icc w.a w.b) :
    lineAt w p i false a t = pref p *
      ordered p (mag i) a (soft p (mag i)) 0 w.a w.b (LogPlane.edge t) := by
  rw [External.ordered w p hi a ht,order_edge hi (fun b => soft_lift p b hi) p a
    w.ha w.hb (ht.2.trans_lt w.hb)]
  cases a
  · let V := (Split.vacuumAt p hi).kernel
    let W := External.both p (mag i)
    have m (f : Wave) : InIn.density (leftMode p false (mag i)) f =
        fun x => -InIn.density V.v f x := by
      funext x
      change -(V.v x)*f x/(x:ℂ)^4 = -(V.v x*f x/(x:ℂ)^4)
      ring
    simp only [m,intervalIntegral.integral_neg]
    change pref p * SoftRetarded.minus V w.a w.b (W true) (W false) t =
      pref p * (-(V.v t) * (∫ x in w.a..t, InIn.density V.u (W false) x) +
      V.u t * ((-(∫ x in t..w.b, InIn.density V.v (W false) x)) -
        -(∫ x in w.a..w.b, InIn.density V.v (W true) x)))
    unfold SoftRetarded.minus
    ring
  · rfl

lemma nonzero (p : Model) (a : Bool) (hk : 0<k) (ht : t<0) : small p a k (LogPlane.edge t) ≠ 0 := by
  let V := Clock.BD.Schlafli.vacuum hk (m:=p.m) (Action.mu_pos p.principal).ne'
  have v : V.u t ≠ 0 := by
    intro z
    have e := V.wronskian t ht
    rw [Vacuum.v,z,map_zero,mul_zero,mul_zero,mul_zero,sub_zero] at e
    exact pow_ne_zero 2 (ofReal_ne_zero.mpr ht.ne) e.symm
  rw [(small_mode p a hk).real _ ht]
  cases a
  · exact v
  · apply mul_ne_zero I_ne_zero
    change conj (V.u t) ≠ 0
    simpa using v

def softEndpoint (p : Model) (k : ℝ) (a : Bool) (B : ℂ) :=
  green p k a (soft p k) B

lemma softZero (p : Model) (hk : 0<k) (a : Bool) (z : ℂ) :
    Tendsto (fun w : Cutoffs =>
      ordered p k a (soft p k) 0 w.a w.b z -
      small p a k z * gap p k a (soft p k) w.b)
      endFilter (𝓝 (softEndpoint p k a 0 z)) := by
  have v : Tendsto (fun w : Cutoffs => Real.log (-w.a)) endFilter atTop :=
    early_log.comp (show Tendsto Cutoffs.a endFilter atBot from tendsto_iff_comap.mpr inf_le_left)
  have g := (soft_sharp p a hk (small_mode p a hk) (fun _ => rfl)).comp v
  have t := (soft_sharp p (!a) hk (other_mode p a hk)
    (fun z => by rw [soft_other];split <;> simp)).comp v
  have h := (((tendsto_const_nhds (x:=prim (incoming p k a (soft p k)) z)).sub g).const_mul
    (large p a k z)).sub_const (small p a k z * prim (outgoing p k a a (soft p k)) z)
  unfold softEndpoint green
  rw [zero_add]
  apply (h.add (t.const_mul (small p a k z))).congr'
  filter_upwards with w
  rw [order_shape hk (fun b => soft_lift p b hk) p a,pt_zero,pt_zero]
  simp only [Function.comp_apply,incoming,outgoing]
  ring

structure Response (p : Model) (k : ℝ) (a : Bool) (S : Bool → Hol)
    (A : ℂ) (W : Wave) (r : ℝ) : Prop where
  solution : ∃ B : ℂ,
    Lift a r W (fun z => A*green p k a S B z) ∧
    Tendsto (fun w : Cutoffs => gap p k a S w.b) endFilter (𝓝 B) ∧
    ∀ᶠ θ in pos0, ∀ z : ℂ,
      Tendsto (fun w : Cutoffs => ordered p k a S θ w.a w.b z)
        endFilter (𝓝 (green p k a S B z))

theorem Response.admits {W : Wave} {A : ℂ} {S : Bool → Hol}
    (v : Response p k a S A W r) : Admits a r W := by
  obtain ⟨_,w,_⟩ := v.solution
  exact ⟨_,w⟩

theorem soft_solved (hp : Physical p P) (ha : p.α ≠ 0) (hi : 0<mag i) (a : Bool) :
    Response p (mag i) a (soft p (mag i)) (pref p) (removed p P a (mag i)) 0 := by
  have h := fun b => soft_lift p b hi
  have := path_limit.neBot
  let U := small p a (mag i)
  let V := gap p (mag i) a (soft p (mag i))
  have c (t : ℝ) (ht : t<0) :
      Tendsto (fun w : Cutoffs => pref p * U (LogPlane.edge t) * V w.b) endFilter
        (𝓝 (removed p P a (mag i) t - pref p * softEndpoint p (mag i) a 0 (LogPlane.edge t))) := by
    apply ((hp.actual i hi a t ht).sub
      ((softZero p hi a (LogPlane.edge t)).const_mul (pref p))).congr'
    have j : Tendsto Cutoffs.a endFilter atBot := tendsto_iff_comap.mpr inf_le_left
    have q : Tendsto Cutoffs.b endFilter future := tendsto_iff_comap.mpr inf_le_right
    filter_upwards [j.eventually (eventually_le_atBot t),q.eventually (Ioo_mem_nhdsLT ht)]
      with w l r
    rw [soft_edge p hi a w ⟨l,r.1.le⟩]
    unfold U V
    ring
  let C := pref p * U (LogPlane.edge (-1))
  have v : C≠0 := mul_ne_zero
    (div_ne_zero (ofReal_ne_zero.mpr ha) (ofReal_ne_zero.mpr p.scale_pos.ne'))
    (nonzero p a hi neg_one_lt_zero)
  obtain ⟨B,d⟩ : ∃ B, Tendsto (fun w : Cutoffs => V w.b) endFilter (𝓝 B) := by
    refine ⟨_,((c (-1) neg_one_lt_zero).div_const C).congr' ?_⟩
    filter_upwards with w
    exact mul_div_cancel_left₀ _ v
  have j := graded hi h p a (neg_lt_zero.mpr hi) B
  rw [add_neg_cancel,max_self] at j
  refine ⟨B,⟨j.scale _,?_⟩,d,green_limit hi h p a (neg_lt_zero.mpr hi) d⟩
  intro x hx
  have n := tendsto_nhds_unique (c x hx) (d.const_mul (pref p * U (LogPlane.edge x)))
  unfold softEndpoint green at n
  unfold green U at *
  linear_combination -n

theorem soft_all (hp : Physical p P) (ha : p.α ≠ 0) (hk : 0<k) (a : Bool) :
    Response p k a (soft p k) (pref p) (removed p P a k) 0 := by
  have i := soft_solved hp ha (i:=Triad.ray k) (by rwa [Triad.radial hk]) a
  rwa [Triad.radial hk] at i

lemma hard_admits (hp : Physical p P) (ha : p.α ≠ 0) (hi : 0<mag i) (a : Bool) :
    Admits a 0 (ExchangeBox.rawLimit p i a) := by
  apply (soft_solved hp ha hi (!a)).admits.flip.congr
  intro t ht
  exact (ExchangeBox.line_limit hp hi a ht).2.symm

lemma centered (hp : Physical p P) (ha : p.α ≠ 0) (hk : 0<k) (a : Bool) :
    Admits a 0 (fun t => Triad.centered p a t k) := by
  have v := (clock a (ix (-p.l))).scale (pref p * SoftRetarded.weight (-p.l) p.m I (extNorm k))
  apply (((soft_all hp ha hk a).admits.sub v).scale ((softScale p k)⁻¹ / pref p)).congr
  intro t ht
  rw [Triad.centered_eq hp a ht hk,measured,External.particular,localTerm]
  ring
end MWZ.BDOrderBC
