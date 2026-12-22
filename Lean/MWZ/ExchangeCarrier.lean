module
public import MWZ.ExchangeSqueezedPathWholeJoin
public import MWZ.ExchangeAbelTerminal
public import MWZ.SpanRemoval
/-! Early-time tests of a mixed hard leg. A finite sum of Fourier
moments is paired with the full soft error at the actual momentum.
The two signed coefficients are retained separately. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCarrier
open MWZ.Window (Model)
open MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeLate
open Clock.Bulk.SoftRetarded (softError)

abbrev Weight := ℝ → ℝ → Wave

def Far (M : Weight) (U : ℝ → Wave) (Z : ℂ) : Prop :=
  (∀ q e : ℝ, 0<q → 0<e → IntegrableOn (fun t => M q e t * U q t) (Iic (-1:ℝ))) ∧
  Reads (fun q e => tail (M q e) (U q)) Z

def origin (H : ℝ → Wave) : Weight := fun _ => H
def gapAt (p : Model) (P : Bool → Wave) (a : Bool) :=
  softError p.l p.m p.c (P a)

structure Controlled (p : Model) (P : Bool → Wave) (a : Bool) (M : Weight)
    (S : Wave) : Prop where
  error : Far M (gapAt p P a) 0
  coeff : ∀ w, Far M (fun _ => Attach.wave p w) (S w)
  bound : ∀ q e : ℝ, 0<e → IntegrableOn (fun t => M q e t * Bulk.power (3/2) t) (Iic (-1:ℝ))

variable {p : Model} {P : Bool → Wave} {a : Bool} {M H : Weight} {S Y : Wave}

lemma Far.plus {U : ℝ → Wave} {v w : ℂ} (h : Far M U v) (b : Far H U w) :
    Far (fun q e t => M q e t + H q e t) U (v+w) := by
  constructor
  · intro q e hq he
    simp only [add_mul]
    exact (h.1 q e hq he).add (b.1 q e hq he)
  apply (h.2.add b.2).congr
  filter_upwards [self_mem_nhdsWithin] with q hq
  filter_upwards [self_mem_nhdsWithin] with e he
  simp only [tail,add_mul]
  exact (integral_add (h.1 q e hq he) (b.1 q e hq he)).symm

lemma Controlled.plus (h : Controlled p P a M S) (b : Controlled p P a H Y) :
    Controlled p P a (fun q e t => M q e t + H q e t) (S+Y) := by
  refine ⟨by simpa only [add_zero] using h.error.plus b.error,
    fun w => (h.coeff w).plus (b.coeff w),?_⟩
  intro q e he
  simp only [add_mul]
  exact (h.bound _ _ he).add (b.bound _ _ he)

lemma Controlled.early (h : Controlled p P a M S) : Early p P a M S :=
  ⟨h.error.2,fun w => (h.coeff w).2⟩

def mono (n : ℕ) (z : ℂ) (K N : Wave) : Weight :=
  fun q e t => N q * (pw n z (freq K q e) t - (e:ℂ) * pw (n+1) z (freq K q e) t)/(t:ℂ)^4

variable {K N : Wave} {k A z : ℂ}

lemma mono_point (n : ℕ) (q e : ℝ) (U : Wave) (t : ℝ) :
    mono n z K N q e t * U t = N q * (entry n z (freq K q e) U t -
      (e:ℂ)*entry (n+1) z (freq K q e) U t) := by
  rw [mono,entry,entry]
  ring

lemma mono_power (n : ℕ) (q e : ℝ) (D : ℂ) {t : ℝ} (ht : t<0) :
    mono n z K N q e t * Bulk.power D t = mono n (z+D) K N q e t * 1 := by
  simp only [mono,pw,Bulk.power,
    cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne')]
  ring

lemma mono_int (n : ℕ) (q : ℝ) {e : ℝ} (hK : ∀ q, (K q).re=0) (he : 0<e)
    {U : Wave} {c r : ℝ} (h : Growth U r c) :
    IntegrableOn (fun t => mono n z K N q e t * U t) (Iic (-1:ℝ)) := by
  simp only [mono_point]
  exact ((h.integrable _ _ (freq_pos hK q he)).sub
    ((h.integrable _ _ (freq_pos hK q he)).const_mul (e:ℂ))).const_mul _

lemma mono_tail (n : ℕ) (q : ℝ) {e : ℝ} (hK : ∀ q, (K q).re=0) (he : 0<e)
    {U : Wave} {c r : ℝ} (h : Growth U r c) :
    tail (mono n z K N q e) U = N q * (moment n z (freq K q e) U -
      (e:ℂ)*moment (n+1) z (freq K q e) U) := by
  simp only [tail,mono_point,integral_const_mul]
  rw [integral_sub (h.integrable n z (freq_pos hK q he))
    ((h.integrable (n+1) z (freq_pos hK q he)).const_mul (e:ℂ)),integral_const_mul]
  rfl

def forecast (n : ℕ) (z k A : ℂ) (p : Model) (w : ℝ) :=
  Triad.factor p w * (A * plain n (z+Δ w) k)

lemma damp_zero : Reads (fun _ e => (e:ℂ)) 0 := by
  apply undamped
  exact (continuous_ofReal.tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))) |>.trans_eq
    (by rw [ofReal_zero])

theorem control_mono (hp : Physical p P) (a : Bool) (n : ℕ)
    (hz : z.re=0) (hK : ∀ q, (K q).re=0) (h : Tendsto K pos0 (𝓝 k)) (hk : k≠0)
    (hN : Tendsto N pos0 (𝓝 A))
    (test : ∀ m : ℕ, Reads (fun q e => moment m z (freq K q e) (gapAt p P a q)) 0) :
    Controlled p P a (mono n z K N) (forecast n z k A p) := by
  obtain ⟨_,d⟩ := soft_growth hp a
  refine ⟨⟨fun q _ hq he => mono_int n q hK he (d.growth q hq),?_⟩,?_,?_⟩
  · have f := (frozen hN).mul ((test n).sub (damp_zero.mul (test (n+1))))
    simp only [mul_zero,sub_zero] at f
    apply f.congr
    filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [self_mem_nhdsWithin] with e he using (mono_tail n q hK he (d.growth q hq)).symm
  · intro w
    have f : (z + Δ w).re < 3 := by norm_num [Δ,ix,hz]
    have d := (const (Triad.factor p w)).mul
      ((frozen hN).mul ((plain_reads n _ f hK h hk).sub
        (damp_zero.mul (plain_reads (n+1) _ f hK h hk))))
    simp only [zero_mul,sub_zero] at d
    have u (q e : ℝ) :
        (fun t => Triad.factor p w * (mono n (z+Δ w) K N q e t * 1)) =ᵐ[volume.restrict (Iic (-1))]
        (fun t => mono n z K N q e t * Attach.wave p w t) := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      rw [← mono_power n q e _ (ExchangeAbel.neg ht),Attach.wave,mul_left_comm]
    refine ⟨fun q _ _ he => ((mono_int n q hK he (z:=z+Δ w) (N:=N) low_const).const_mul
      (Triad.factor p w)).congr (u q _),d.congr ?_⟩
    filter_upwards with q
    filter_upwards [self_mem_nhdsWithin] with e he
    rw [tail,← integral_congr_ae (u q e),integral_const_mul]
    exact congrArg (Triad.factor p w * ·) (mono_tail n q hK he low_const).symm
  · intro q e he
    apply (mono_int n q hK he (N:=N) (z:=z+3/2) low_const).congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht using
      (mono_power n q e _ (ExchangeAbel.neg ht)).symm
end MWZ.ExchangeCarrier
