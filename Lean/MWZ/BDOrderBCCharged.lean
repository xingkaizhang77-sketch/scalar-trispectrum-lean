module
public import MWZ.BDOrderBCSoft
/-! Inner charged convolution of (b) and both contractions of (c).
Use the real solution only on the real edge. Both incoming primitives
are fixed by a genuine tilted ray. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.ExchangeCharged MWZ.External SoftRetarded
variable {p : Model} {P : Bool → Wave} {k t : ℝ} {i : Vec}
  {W : Bool → Wave} {S : Bool → Hol}

lemma basepoint : LogPlane.edge (-1) = 0 := by simp [LogPlane.edge]

lemma pastMatch {U H : ℝ → Wave} {m : ℝ}
    (z : Takes U H) (c : Reg (density (U m) (H m)))
    (f : Lift a r (density (U m) (H m)) F) (hr : r<0) :
    primi (U m) (H m) (-1) = -bd a (vol F) := by
  have j := f.switched hr neg_one_lt_zero
  rw [tail,basepoint,LogPlane.zero (f:=vol F) f.grade.time.diff,zero_sub] at j
  refine unique ?_ j
  obtain ⟨b,d,_⟩ := carry z c neg_one_lt_zero
  refine ⟨_,d,?_⟩
  filter_upwards [self_mem_nhdsWithin] with e he
  apply (intervalIntegral_tendsto_integral_Iic (-1:ℝ) (b e he) (tendsto_id (x:=atBot))).congr'
  filter_upwards [eventually_le_atBot (-1:ℝ)] with T hT
  apply intervalIntegral.integral_congr
  intro t ht
  rw [id_eq,uIcc_of_le hT] at ht
  dsimp only
  rw [abs_of_neg (ht.2.trans_lt neg_one_lt_zero)]

lemma lateMatch (hk : 0<k) (hs : ∀ b, Lift b r (W b) (S b))
    (z : Local p a (fun _ => k) (fun b _ => W b)) :
    Tendsto (fun w : Cutoffs => gap p k a S w.b) endFilter
      (𝓝 (span (leftMode p a k) (W a) (W (!a)) (-1))) := by
  let V := leftMode p a k
  have d := z.gapInt 0 (-1) neg_one_lt_zero
  let H := gapWave V (W a) (W (!a))
  have u : IntervalIntegrable H volume (-1) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le neg_one_lt_zero.le).mpr d
  have v := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0) (b₁ := (-1:ℝ))
    (b₂ := 0) (a := (-1:ℝ)) (f := H) (μ := volume)
    (measure_singleton 0) (by simpa [max_eq_right (neg_one_lt_zero (R:=ℝ)).le] using u)).tendsto
  have e := (v.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT neg_one_lt_zero))).comp
    (show Tendsto Cutoffs.b endFilter future from tendsto_iff_comap.mpr inf_le_right)
  rw [intervalIntegral.integral_of_le neg_one_lt_zero.le] at e
  apply e.congr'
  filter_upwards with w
  have l := ((large_mode p a hk).density (hs a)).ftc neg_one_lt_zero w.hb
  have jn := ((other_mode p a hk).density (hs (!a))).ftc neg_one_lt_zero w.hb
  have j b : IntervalIntegrable (density V (W b)) volume (-1) w.b :=
    ((density_cont (free_pair p a hk).1 (z.regular b 0)).mono
      (negInterval neg_one_lt_zero w.hb)).intervalIntegrable
  have b : H = fun t => density V (W a) t - density V (W (!a)) t := by
    funext t
    simp only [H,gapWave,density,mul_sub,sub_div]
  dsimp only [Function.comp_apply]
  rw [b,intervalIntegral.integral_sub (j a) (j (!a))]
  unfold V gap outgoing
  rw [l,jn,basepoint,LogPlane.zero (f:=vol (weight (large p a k) (S a))) ((large_mode p a hk).density (hs a)).grade.time.diff,
    LogPlane.zero (f:=vol (weight (large p a k) (S (!a)))) ((other_mode p a hk).density (hs (!a))).grade.time.diff]
  ring

lemma charged_solution (hk : 0<k) (hr : r<0) (hs : ∀ b, Lift b r (W b) (S b))
    (z : Local p a (fun _ => k) (fun b _ => W b))
    (u : Routed p P a (fun _ => k) (fun _ => k) (fun b _ => W b)) :
    Response p k a S 1 (hard p k a W) (max 0 (k+r)) := by
  have d := lateMatch hk hs z
  refine ⟨_,⟨(graded hk hs p a hr _).scale _,?_⟩,d,green_limit hk hs p a hr d⟩
  intro x hx
  have b (m) := density_cont (free_pair p a hk).1 (z.regular m 0)
  have f := density_cont (free_pair p a hk).2.1 (z.regular a 0)
  have j := pastMatch (m:=0) (u a).right f ((small_mode p a hk).density (hs a)) (by linarith)
  have v := pastMatch (m:=0) (u (!a)).left (b (!a)) ((other_mode p a hk).density (hs (!a))) (by linarith)
  have e := ((carry (q:=0) (u a).right f hx).2.2)
  have l := ((carry (q:=0) (u a).left (b a) hx).2.2)
  have n := ((glue (fun _ => hk) z u 0).2 x hx).2
  rw [e,l,freeConst,rightConst,j,v] at n
  simp only [phys,tailGap,L,R] at n
  rw [((small_mode p a hk).density (hs a)).ftc neg_one_lt_zero hx,
    ((large_mode p a hk).density (hs a)).ftc neg_one_lt_zero hx,basepoint,
    LogPlane.zero (f:=vol (weight (large p a k) (S a))) ((large_mode p a hk).density (hs a)).grade.time.diff,
    LogPlane.zero (f:=vol (weight (small p a k) (S a))) ((small_mode p a hk).density (hs a)).grade.time.diff] at n
  rw [green,tail,large_real p a hk hx,(small_mode p a hk).real _ hx,n]
  unfold incoming outgoing
  ring

lemma across {u : ℝ} (ht : 0<t) (hu : 0<u) (a : Bool) (c : ℂ) :
    Admits a (-t+-u) (cross (Dyson.leg t a) (Dyson.leg u a) c) := by
  have h := ((light_v a ht).mul (light_v a hu)).add (((light_f a ht).scale c).mul (light_f a hu))
  apply (h.tmul.tmul.scale (-1)).congr
  intro x _
  unfold Bulk.cross contraction
  ring

lemma forces (hp : Physical p P) (ha : p.α ≠ 0) (c : Bool)
    (ht : 0<t) (hi : 0<mag i) (k : ℝ) (a : Bool) :
    Admits a (-t) (ExchangeCharged.source p c k t i a) := by
  cases c
  · have j := ((light_f a ht).mul (light_f a hi)).scale (-1)
    have l := (across ht hi a (Bulk.dot t (mag i) k)).scale (2*Attach.d p*Attach.bg p)
    apply (((clock a (ix p.l)).lmul (j.add l)).mono (show -t+-mag i ≤ -t by linarith)).congr
    intro x _
    simp [ExchangeCharged.source,Attach.sourceB]
  · exact (light_v a ht).tneg.rmul (hard_admits hp ha hi a)

theorem charged (hp : Physical p P) (ha : p.α ≠ 0) (c a : Bool)
    (hk : 0<k) (ht : 0<t) (hi : 0<mag i) (hk' : k<t+mag i) :
    ∃ S : Bool → Hol, (∀ b, Lift b (-t) (ExchangeCharged.source p c k t i b) (S b)) ∧
      Response p k a S 1 (hard p k a (ExchangeCharged.source p c k t i)) (max 0 (k+-t)) := by
  obtain ⟨u,v⟩ := stationary hp ha c hk ht hi hk'
  choose S l using forces hp ha c ht hi k
  exact ⟨S,l,charged_solution hk (neg_lt_zero.mpr ht) l (u a) (v a)⟩
end MWZ.BDOrderBC
