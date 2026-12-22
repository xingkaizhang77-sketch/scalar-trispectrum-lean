module
public import Clock.Paper

/-! Momentum dependence of the projected external-soft channels.

Use the hard sum as momentum unit, k_soft = 1/P. In (B.5) and (C.1) we
change variables from η to x = −k_soft η, keeping the scaled Abel tilt and the
late-time counterterm. The remaining mixed integral (B.14) is already
in hard units. Its soft leg must be evaluated at the original hard time.
All signals below have the common dimensional factors of (B.18) and
(C.7) removed, including k_soft⁻³. They retain the complex orientation. -/
open Complex Set
@[expose] public noncomputable section
namespace Clock.Paper
open InIn

/-- Finite part in the soft time coordinate, with the endpoints chosen
at fixed hard times. The polynomial includes both couplings in (C.1). -/
def hardAt (P w : ℝ) (z : ℂ) (f : ℂ → ℂ) (a : ℝ) :=
  (∫ x in a/P..a⁻¹/P, InIn.M (s w) (z*P) x * f (P*x)) +
    f 0 * ((↑(a/P:ℝ):ℂ)^s w / s w)

private lemma scale_power {P y : ℝ} (hp : 0 < P) (hy : 0 < y) (v : ℂ) :
    (↑(y/P:ℝ):ℂ)^v = (P:ℂ)^(-v)*(y:ℂ)^v := by
  have h := ofReal_ne_zero.mpr hp.ne'
  have g : (y:ℂ)^v = (P:ℂ)^v * (↑(y/P:ℝ):ℂ)^v := by
    rw [← mul_cpow_ofReal_nonneg hp.le (div_pos hy hp).le,← ofReal_mul,mul_div_cancel₀ _ hp.ne']
  rw [g,cpow_neg,inv_mul_cancel_left₀ (cpow_ne_zero_iff.mpr (.inl h))]

theorem hardAt_scale {P a : ℝ} (hp : 0 < P) (ha : 0 < a) (hs : a < 1)
    (w : ℝ) (z : ℂ) (f : ℂ → ℂ) :
    hardAt P w z f a = (P:ℂ)^(-s w) *
      ((∫ y in a..a⁻¹, InIn.M (s w) z y * f y) + f 0 * ((a:ℂ)^s w / s w)) := by
  have np := ofReal_ne_zero.mpr hp.ne'
  rw [hardAt,← intervalIntegral.inv_smul_integral_comp_div,real_smul,
    scale_power hp ha,mul_add ((P:ℂ)^(-s w))]
  apply congrArg₂ (· + ·)
  · rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    simp only [InIn.M]
    rw [scale_power hp (pos ha hs hy),ofReal_div,mul_div_cancel₀ _ np,
      mul_assoc z (↑P:ℂ),mul_div_cancel₀ _ np,show -(s w-1) = -s w+1 by ring,
      cpow_add _ _ np,cpow_one,ofReal_inv]
    field_simp
  · ring

private lemma phase_scale {P : ℝ} (hp : 0 < P) (w : ℝ) :
    (P:ℂ)^(-s w) / (P:ℂ)^3 =
      ↑(P^(-(3/2:ℝ))) * Complex.exp (-ix (w*Real.log P)) := by
  have np := ofReal_ne_zero.mpr hp.ne'
  rw [← cpow_ofNat,← cpow_sub _ _ np,ofReal_cpow hp.le,
    cpow_def_of_ne_zero np,cpow_def_of_ne_zero np,← exp_add]
  congr 1
  unfold s ix
  push_cast
  rw [ofReal_log hp.le]
  ring

/-- One term of the soft projection used in SoftRetarded.softError, with
the common external k⁻³ removed. The remaining integrals in (B.14) use
the hard time t throughout. -/
def softAt (k l y t : ℝ) :=
  (k:ℂ)^3 * (k:ℂ)^(-(3/2:ℂ)+ix l) * Bulk.power (3/2) t * (↑(-k*t:ℝ):ℂ)^ix y

section
open Bulk.SoftRetarded MeasureTheory Filter
open scoped Topology

/-- Remainder of the two projected soft terms after subtraction of the
particular solution. k³ removes the external normalization. -/
def softRemainder (l m : ℝ) (c : ℂ) (F : Wave) (k t : ℝ) :=
  (k:ℂ)^3 * (rescale k l F t - localTerm (-l) m I (Bulk.extNorm k) t) -
    c * (BD.g l m m * softAt k l m t + BD.g l m (-m) * softAt k l (-m) t)

lemma softAt_split {k : ℝ} (hk : 0 < k) (l m : ℝ) (c : ℂ) (F : Wave) (t : ℝ) :
    softRemainder l m c F k t =
      (k:ℂ)^3 * (k:ℂ)^(-(3/2:ℂ)+ix l) * softError l m c F k t := by
  have hn : (k:ℂ)^(-(3/2:ℂ)+ix l) ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hk.ne'))
  unfold softRemainder softError oscillations softAt
  conv_rhs => rw [mul_assoc,mul_sub,mul_div_cancel₀ _ hn]
  ring

/-- The same test functions as in Paper.SoftLines control the remainder
at the scale of the signal, before removing either hard regulator. -/
theorem weighted_softAt {l m c : ℝ} {F : Wave} (h : Weighted l m c F)
    {D : Set ℝ} (md : MeasurableSet D) (hd : D ⊆ Iio 0) (W : Wave)
    (hw : IntegrableOn (fun t => W t * Bulk.power (3/2) t) D) :
    Tendsto (fun k : ℝ => (∫ t in D, W t * softRemainder l m c F k t) /
      ((k:ℂ)^3 * (k:ℂ)^(-(3/2:ℂ)+ix l))) (𝓝[>] 0) (𝓝 0) := by
  apply (h D md hd W hw).congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have kn := ofReal_ne_zero.mpr (mem_Ioi.mp hk).ne'
  have hn : (k:ℂ)^3 * (k:ℂ)^(-(3/2:ℂ)+ix l) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ kn) (cpow_ne_zero_iff.mpr (.inl kn))
  apply (eq_div_iff hn).mpr
  rw [← integral_mul_const]
  apply setIntegral_congr_fun md
  intro t _
  simp only [softAt_split (mem_Ioi.mp hk)]
  ring

end

lemma softAt_factor {k t : ℝ} (hk : 0 < k) (ht : t < 0) (l y : ℝ) :
    softAt k l y t = softAt k l y (-1) * Bulk.power (Δ y) t := by
  have nt := ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'
  simp only [softAt,Bulk.power,neg_neg,ofReal_one,one_cpow,mul_neg_one]
  rw [neg_mul,← mul_neg,ofReal_mul,mul_cpow_ofReal_nonneg hk.le (neg_pos.mpr ht).le,
    Δ,cpow_add _ _ nt]
  ring

/-- The reference time −1 factors out of either branch of the mixed
integral before the window limits, for any remaining hard kernel. -/
theorem mixedAt_factor {k a b : ℝ} (hk : 0 < k) (ha : a < 0) (hb : b < 0) (l y : ℝ)
    (W : Wave) :
    (∫ t in a..b, softAt k l y t * W t) =
      softAt k l y (-1) * (∫ t in a..b, Bulk.power (Δ y) t * W t) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [softAt_factor hk (mem_Iio.mp (negInterval ha hb ht)),mul_assoc]

lemma softAt_scale {P : ℝ} (hp : 0 < P) (l m : ℝ) :
    softAt (1/P) l (-m) (-1) = (P:ℂ)^(-s (l-m)) / (P:ℂ)^3 := by
  have nk := ofReal_ne_zero.mpr (div_pos one_pos hp).ne'
  have np := ofReal_ne_zero.mpr hp.ne'
  simp only [softAt,Bulk.power,neg_neg,ofReal_one,one_cpow,mul_neg_one,mul_one]
  rw [← cpow_ofNat,← cpow_add _ _ nk,← cpow_add _ _ nk,scale_power hp one_pos,
    ofReal_one,one_cpow,mul_one,← cpow_ofNat,← cpow_sub _ _ np]
  congr 1
  unfold s ix
  push_cast
  ring

/-- The time measure, background phase and one projected soft component
of (B.2), in conformal time. The normalization k³ in softAt is undone. -/
def timeDensity (k l y t : ℝ) :=
  (-1/(t:ℂ))^4 * Bulk.power (ix l) t * (softAt k l y t / (k:ℂ)^3)

/-- With x = −kη, the soft-leg normalization and the Jacobian cancel.
The hard interaction and the heavy late power enter with the same sign. -/
lemma timeDensity_scale {k x : ℝ} (hk : 0 < k) (hx : 0 < x) (l y : ℝ) :
    (k:ℂ)⁻¹ * timeDensity k l y (-(x/k)) = (x:ℂ)^(s (l+y)-1) := by
  have kn := ofReal_ne_zero.mpr hk.ne'
  have xn := ofReal_ne_zero.mpr hx.ne'
  have xx := ofReal_ne_zero.mpr (div_pos hx hk).ne'
  have e : (↑(x/k:ℝ):ℂ)^(ix l + 3/2) =
      (x:ℂ)^(ix l + 3/2) / (k:ℂ)^(ix l + 3/2) := by
    apply (eq_div_iff (cpow_ne_zero_iff.mpr (.inl kn))).mpr
    rw [← mul_cpow_ofReal_nonneg (div_pos hx hk).le hk.le,← ofReal_mul,div_mul_cancel₀ _ hk.ne']
  have v : (k:ℂ)^(-(3/2:ℂ)+ix l) / (k:ℂ)^(ix l + 3/2) = 1/(k:ℂ)^3 := by
    rw [← cpow_sub _ _ kn,show (-(3/2:ℂ)+ix l)-(ix l+3/2) = -3 by ring,
      cpow_neg,cpow_ofNat,one_div]
  have g : (x:ℂ)^(ix l+3/2) * (x:ℂ)^ix y / (x:ℂ)^4 = (x:ℂ)^(s (l+y)-1) := by
    rw [← cpow_add _ _ xn,← cpow_ofNat,← cpow_sub _ _ xn]
    congr 1
    unfold s ix
    push_cast
    ring
  rw [timeDensity,Bulk.power,softAt,Bulk.power,neg_neg,
    show -k * -(x/k) = x by rw [neg_mul_neg,mul_div_cancel₀ _ hk.ne'],← g]
  rw [show (↑(x/k:ℝ):ℂ)^(ix l) =
      ((x:ℂ)^(ix l + 3/2) / (k:ℂ)^(ix l + 3/2)) / (↑(x/k:ℝ):ℂ)^(3/2:ℂ) by
      rw [← e,cpow_add _ _ xx,mul_div_cancel_right₀ _ (cpow_ne_zero_iff.mpr (.inl xx))],
    show (k:ℂ)^(-(3/2:ℂ)+ix l) = 1/(k:ℂ)^3 * (k:ℂ)^(ix l+3/2) from
      (div_eq_iff (cpow_ne_zero_iff.mpr (.inl kn))).mp v,ofReal_neg,ofReal_div]
  field_simp [cpow_ne_zero_iff.mpr (.inl kn),
    cpow_ne_zero_iff.mpr (.inl (div_ne_zero xn kn))]

/-- The projected hard endpoint in hard units, before the change of
integration variable. The subtraction uses the constant hard polynomial
and exactly the soft factor taken outside the mixed integrals. -/
def timeEnd (P l y : ℝ) (z : ℂ) (f : ℂ → ℂ) (a : ℝ) :=
  let k := 1/P
  (∫ t in -a⁻¹..-a, timeDensity k l y t * exp (z*t) * f (-t)) +
    f 0 * (softAt k l y (-1) / (k:ℂ)^3) * ((a:ℂ)^s (l+y) / s (l+y))

theorem timeEnd_eq {P a : ℝ} (hp : 0 < P) (ha : 0 < a)
    (l y : ℝ) (z : ℂ) (f : ℂ → ℂ) :
    timeEnd P l y z f a = hardAt P (l+y) z f a := by
  let k := 1/P
  have hk : 0 < k := div_pos one_pos hp
  have np := ofReal_ne_zero.mpr hp.ne'
  have h (x : ℝ) : (x/P)/k = x := by unfold k;field_simp
  unfold timeEnd hardAt
  apply congrArg₂ (· + ·)
  · rw [← intervalIntegral.integral_comp_neg]
    let F (t : ℝ) := timeDensity k l y (-t) * exp (z*↑(-t)) * f (-↑(-t))
    have u := intervalIntegral.inv_smul_integral_comp_div (a := a/P) (b := a⁻¹/P) F k
    rw [h,h,real_smul,← intervalIntegral.integral_const_mul] at u
    rw [← u]
    apply intervalIntegral.integral_congr
    intro x hx
    have px : 0 < x := (lt_min (div_pos ha hp) (div_pos (inv_pos.mpr ha) hp)).trans_le hx.1
    have q : x/k = P*x := by unfold k;field_simp
    simp only [F,← mul_assoc,ofReal_inv,timeDensity_scale hk px]
    simp only [q,InIn.M,ofReal_neg,ofReal_mul,← mul_assoc,
      neg_neg,mul_neg]
  · have b := softAt_scale hp l (-y)
    rw [neg_neg,sub_neg_eq_add] at b
    have e : (↑(a/P:ℝ):ℂ)^s (l+y) = (P:ℂ)^(-s (l+y)) * (a:ℂ)^s (l+y) := by
      rw [cpow_neg,← div_eq_inv_mul]
      apply (eq_div_iff (cpow_ne_zero_iff.mpr (.inl np))).mpr
      rw [← mul_cpow_ofReal_nonneg (div_pos ha hp).le hp.le,← ofReal_mul,
        div_mul_cancel₀ _ hp.ne']
    rw [b,e,ofReal_div,ofReal_one]
    field_simp

/-- The tilted legs of the quartic and equal-hard-pair integrals. -/
def triangleAt (P l m : ℝ) (r t u j : ℂ) : Reg := fun e a =>
  timeEnd P l (-m) (tilt j e) (fun y => three r t u (tilt j e * y)) a

def pairAt (P l m : ℝ) (p : End) (j : ℂ) : Reg := fun e a =>
  let z := tilt j e
  timeEnd P l (-m) z (fun y => p.u * leg (z*y) + p.v * (y^2/4*(1+z*y+(z*y)^2/2))) a

lemma triangleAt_scale {P a : ℝ} (hp : 0 < P) (ha : 0 < a) (hs : a < 1)
    (l m : ℝ) (r t u j : ℂ) (e : ℝ) :
    triangleAt P l m r t u j e a = (P:ℂ)^(-s (l-m)) * InIn.hard (l-m) (three r t u) j e a := by
  rw [triangleAt,timeEnd_eq hp ha,← sub_eq_add_neg,hardAt_scale hp ha hs]
  simp only [InIn.hard,fp,InIn.vertex,three,mul_zero,add_zero,one_mul]

lemma pairAt_scale {P a : ℝ} (hp : 0 < P) (ha : 0 < a) (hs : a < 1)
    (l m : ℝ) (p : End) (j : ℂ) (e : ℝ) (hw : p.w = l-m) :
    pairAt P l m p j e a = (P:ℂ)^(-s p.w) * p.raw j e a := by
  simp only [pairAt,timeEnd_eq hp ha,← sub_eq_add_neg,← hw,hardAt_scale hp ha hs,End.raw,End.ct,leg,mul_zero,zero_div,
    add_zero,one_pow,mul_one]
  congr 2
  · apply intervalIntegral.integral_congr
    intro y _
    unfold End.k InIn.vertex leg diff
    ring
  · ring

/-- The external-leg ratios in soft units are P r, P t, P u. -/
def quarticAt (P l m : ℝ) (r t u : ℂ) : Reg := fun e a =>
  (triangleAt P l m r t u (-I) e a - triangleAt P l m r t u I e a) /
    ((P*r)*(P*t)*(P*u))

lemma quarticAt_scale {P a : ℝ} (hp : 0 < P) (ha : 0 < a) (hs : a < 1)
    (l m : ℝ) (r t u : ℂ) (e : ℝ) :
    quarticAt P l m r t u e a = ((P:ℂ)^(-s (l-m)) / (P:ℂ)^3) * InIn.quartic (l-m) r t u e a := by
  simp only [quarticAt,triangleAt_scale hp ha hs,InIn.quartic,div_eq_mul_inv,mul_inv,← inv_pow]
  ring

/-- One orientation of (C.1), including the derivative contraction.
The p³ in the common bispectrum prefactor has been extracted. -/
def squeezedAt (α c l m P : ℝ) : Reg := fun e a =>
  let p := hard α c l m (-m)
  BD.both α (1-c) l m (-m) e * (-I) *
    (pairAt P l m p I e a - pairAt P l m p (-I) e a) / (P:ℂ)^3

/-- One orientation of the four routed diagrams. H is the hard-unit
(B.14), with propagator time already measured in units of 1/k₁₂₃. -/
def singleAt (α c l m r t u P : ℝ) (H : ℂ) : Reg := fun e a =>
  let g := BD.both α (1-c) l m (-m) e
  Bulk.sum (routed α c l m (-m) (g*quarticAt P l m r t u e a)
    (g*(softAt (1/P) l (-m) (-1)*H)))

theorem squeezedAt_eval {α c l m P : ℝ} {z : ℂ} (hp : 0 < P)
    (h : Evaluates (squeezed α c l m) z) :
    Evaluates (squeezedAt α c l m P)
      (↑(P^(-(3/2:ℝ))) * (z * Complex.exp (-ix ((l-m)*Real.log P)))) := by
  rw [mul_comm z,← mul_assoc,← phase_scale hp]
  apply (h.scale _).congr
  intro e a ha hs
  have hw : (hard α c l m (-m)).w = l-m := by simp only [hard,sub_eq_add_neg]
  simp only [squeezed,squeezedAt,pairAt_scale hp ha hs l m _ _ _ hw,hw]
  ring

private lemma sum_scale (d l t z h q H v : ℂ) :
    v * Bulk.sum (Bulk.route d l t z h q H) = Bulk.sum (Bulk.route d l t z h (v*q) (v*H)) := by
  simp only [Bulk.sum,Bulk.route,Bulk.charged,Bulk.source,Bulk.pinch,Bulk.current,
    Bulk.split,Bulk.move]
  ring

theorem singleAt_eval {α c l m r t u P : ℝ} {H z : ℂ} (hp : 0 < P)
    (h : Evaluates (singleSoft α c l m r t u H) z) :
    Evaluates (singleAt α c l m r t u P H)
      (↑(P^(-(3/2:ℝ))) * (z * Complex.exp (-ix ((l-m)*Real.log P)))) := by
  rw [mul_comm z,← mul_assoc,← phase_scale hp]
  apply (h.scale _).congr
  intro e a ha hs
  simp only [singleSoft,singleAt,quarticAt_scale hp ha hs,softAt_scale hp,routed,sum_scale]
  rw [mul_left_comm _ (BD.both _ _ _ _ _ _),mul_left_comm _ (BD.both _ _ _ _ _ _) H]

section
open Bulk.SK

/-- The unreduced numerator of (B.14) on one routing, evaluated with
the momentum-dependent projected soft leg at each integration point. -/
def mixedWindow (k l p q : ℝ) {m r : ℝ} (L : Bulk.Kernel r (Δ m)) (C : Bulk.Cutoffs) :=
  let A := plus l p q L C
  let B := minus l p q L C
  16*I*((p:ℂ)*q*r)^2*
    ((∫ x in C.a..C.b, lhs (softAt k l m) (Bulk.dp A.V A.W) A.G.f x) -
     (∫ x in C.a..C.b, lhs (softAt k l m) (Bulk.dp B.V B.W) B.G.f x))

lemma mixedWindow_eq {k m r : ℝ} (hk : 0 < k) (l p q : ℝ)
    (L : Bulk.Kernel r (Δ m)) (C : Bulk.Cutoffs) :
    mixedWindow k l p q L C = softAt k l m (-1) * integral l p q L C := by
  have F (S D G : Wave) : (∫ x in C.a..C.b, lhs S D G x) =
      ∫ x in C.a..C.b, S x * ((-1/(x:ℂ))^3 * D x * G x) := by
    apply intervalIntegral.integral_congr
    intro x _
    unfold lhs
    ring
  simp only [mixedWindow,integral,F,mixedAt_factor hk C.ha C.hb]
  ring

def mixedAt (k l m p q r : ℝ) : Reg :=
  if h : 0 < r ∧ m ≠ 0 then
    observation (mixedWindow k l p q (BD.Schlafli.vacuum h.1 (neg_ne_zero.mpr h.2)).kernel)
  else fun _ _ => 0

lemma mixedAt_eq {k : ℝ} (hk : 0 < k) (l m p q r e a : ℝ) :
    mixedAt k l m p q r e a = softAt k l (-m) (-1) * mixedLine l m p q r e a := by
  unfold mixedAt mixedLine
  split
  · rename_i h
    let L := (BD.Schlafli.vacuum h.1 (neg_ne_zero.mpr h.2)).kernel
    have eq (t : ℝ) : sampleAt (mixedWindow k l p q L) a t =
        softAt k l (-m) (-1) * sampleAt (integral l p q L) a t := by
      unfold sampleAt
      split
      · exact mixedWindow_eq hk _ _ _ _ _
      · rw [mul_zero]
    unfold observation average
    dsimp only [L] at eq
    simp only [eq,mul_left_comm (weightAt e _) (softAt _ _ _ _),
      intervalIntegral.integral_const_mul]
    ring
  · rw [mul_zero]

def triangleAtLine (l m r t u P : ℝ) : Reg := fun e a =>
  mixedAt (1/P) l m t u r e a + mixedAt (1/P) l m u r t e a +
    mixedAt (1/P) l m r t u e a

theorem triangleAtLine_eval {l m r t u P : ℝ} {H : ℂ} (hp : 0 < P)
    (hH : Evaluates (triangleLine l m r t u) H) :
    Evaluates (triangleAtLine l m r t u P) (softAt (1/P) l (-m) (-1) * H) := by
  apply (hH.scale _).congr
  intro e a _ _
  simp only [triangleAtLine,triangleLine,mixedAt_eq (div_pos one_pos hp),mul_add]

/-- Full momentum dependence in the projected integrals. H is computed
with the two physical time integrations and the three hard routings. -/
def physicalSingleAt (α c l m r t u P : ℝ) : Reg := fun e a =>
  let g := BD.both α (1-c) l m (-m) e
  Bulk.sum (routed α c l m (-m) (g*quarticAt P l m r t u e a)
    (g*abel (triangleAtLine l m r t u P)))

theorem physicalSingleAt_eval {α c l m r t u P : ℝ} {H z : ℂ} (hp : 0 < P)
    (hH : Evaluates (triangleLine l m r t u) H)
    (h : Evaluates (singleSoft α c l m r t u H) z) :
    Evaluates (physicalSingleAt α c l m r t u P)
      (↑(P^(-(3/2:ℝ))) * (z * Complex.exp (-ix ((l-m)*Real.log P)))) := by
  apply (singleAt_eval hp h).congr
  intro e a _ _
  simp only [physicalSingleAt,singleAt,abel_eq (triangleAtLine_eval hp hH)]

end
end Clock.Paper
