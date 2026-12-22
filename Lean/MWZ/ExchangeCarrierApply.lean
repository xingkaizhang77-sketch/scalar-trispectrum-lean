module
public import MWZ.ExchangeCarrierTail
public import MWZ.ExchangeDirectSplit
/-! Summable early-time representations close under addition. At fixed
physical momentum the current integral includes the full mixed soft
leg, before either of the frequency samples is taken. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCarrier
open MWZ.Window (Model)
open MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeLate

def Matched (p : Model) (P : Bool → Wave) (a : Bool) (M : Weight) :=
  ∃ S, Controlled p P a M S ∧ Controlled p P a (origin (M 0)) S

variable {p : Model} {P : Bool → Wave} {a : Bool} {M H : Weight} {z : ℂ}
lemma Matched.plus (m : Matched p P a M) (h : Matched p P a H) :
    Matched p P a (fun q e t => M q e t + H q e t) := by
  obtain ⟨_,i,j⟩ := m
  obtain ⟨_,s,t⟩ := h
  exact ⟨_,i.plus s,j.plus t⟩

lemma Matched.congr (m : Matched p P a M) (h : ∀ q e t, t≤ -1 → M q e t = H q e t) :
    Matched p P a H := by
  have g {A B : Weight} {U : ℝ → Wave} {x : ℂ} (u : Far A U x)
      (b : ∀ q e t, t≤ -1 → A q e t = B q e t) : Far B U x := by
    have r (q e) : (fun t => A q e t * U q t) =ᵐ[volume.restrict (Iic (-1))]
        (fun t => B q e t * U q t) :=
      (ae_restrict_mem measurableSet_Iic).mono fun t ht => congrArg (· * U q t) (b q e t ht)
    exact ⟨fun q e l v => (u.1 q e l v).congr (r q e),u.2.congr
      (.of_forall fun q => .of_forall fun e => integral_congr_ae (r q e))⟩
  have f {A B : Weight} {S : Wave} (u : Controlled p P a A S)
      (b : ∀ q e t, t≤ -1 → A q e t = B q e t) : Controlled p P a B S := by
    refine ⟨g u.error b,fun w => g (u.coeff w) b,fun q e he => (u.bound q e he).congr ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht using
      congrArg (· * Bulk.power (3/2) t) (b q e t ht)
  obtain ⟨_,u,v⟩ := m
  exact ⟨_,f u h,f v (fun _ => h 0)⟩

lemma mono_matched (hp : Physical p P) (ha : p.α ≠ 0) (a : Bool)
    (n : ℕ) (hz : z.re=0) {K N : Wave}
    (hK : ∀ q, (K q).re=0) (h : Tendsto K pos0 (𝓝 (K 0))) (hk : K 0≠0)
    (hN : Tendsto N pos0 (𝓝 (N 0))) : Matched p P a (mono n z K N) := by
  have f := generalized hp ha z hz
  exact ⟨_,control_mono hp a n hz hK h hk hN (fun m => f m a K _ hK h hk),
    control_mono hp a n hz (fun _ => hK 0) tendsto_const_nhds hk
      tendsto_const_nhds (fun m => f m a _ _ (fun _ => hK 0) tendsto_const_nhds hk)⟩

lemma residue_matched (hp : Physical p P) (a : Bool) {R : ℝ → Wave} {C : ℝ} (h : Residue R C) :
    Matched p P a (fromCurrent R) :=
  ⟨_,residue_control hp a h,residue_control hp a (R:=fun _ => R 0)
    (C:=C) ⟨fun _ => h.regular 0, fun _ => h.small 0,fun _ _ => tendsto_const_nhds⟩⟩

structure FinalTime (M : Weight) : Prop where
  regular : ∀ q e, Reg (M q e)
  envelope : ∀ q e, 0≤e → ∃ C, ∀ t ∈ late, ‖M q e t * Bulk.power (3/2) t‖ ≤ C*profile t
  fixed : ∀ q, Tests (M q) (M q 0)
  moving : Tests (fun q => M q 0) (M 0 0)

def coefficient (p : Model) (M : Weight) (v q e : ℝ) :=
  ∫ t in Iio (0:ℝ), M q e t * Attach.wave p v t
def unexpanded (p : Model) (a : Bool) (M : Weight) (q e : ℝ) :=
  ∫ t in Iio (0:ℝ), M q e t * Triad.centered p a t q

structure Result (p : Model) (P : Bool → Wave) (a : Bool) (M : Weight) (H : ℝ → Wave) : Prop where
  integrable : ∀ᶠ q in pos0, ∀ e, 0<e → ExchangeDirect.Measured p a p.m (M q e)
  ref : ∀ e, 0<e → ExchangeDirect.Measured p a p.m (H e)
  compared : Whole p P a H M
  terminal : ∀ v : ℝ, v^2=p.m^2 → ∃ A : ℂ,
    Tendsto (coefficient p (origin H) v 0) pos0 (𝓝 A) ∧
    Terminal (unexpanded p a M) v A

lemma measure (hp : Physical p P) (ha : p.α ≠ 0) (d : Matched p P a M) (w : FinalTime M)
    {v : ℝ} (hv : v^2=p.m^2) (q : ℝ) {e : ℝ} (he : 0<e) : ExchangeDirect.Measured p a v (M q e) := by
  obtain ⟨_,c,_⟩ := d
  obtain ⟨C,b⟩ := w.envelope q e he.le
  apply ExchangeDirect.full hp ha hv
  have r : IntegrableOn (fun t => M q e t * Bulk.power (3/2) t) late := by
    apply (area.const_mul C).mono'
    · exact (((w.regular q e).mul (regPow _)).mono Ioo_subset_Iio_self).aestronglyMeasurable
        measurableSet_Ioo
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht => b t ht
  refine ((c.bound q e he).union r).mono_set ?_
  intro t ht
  exact (le_or_gt t (-1)).imp id (fun u => ⟨u,ht⟩)

theorem apply_matched (hp : Physical p P) (ha : p.α ≠ 0) (d : Matched p P a M) (w : FinalTime M) :
    Result p P a M (M 0) := by
  have m (q e : ℝ) (he : 0<e) := measure hp ha d w (v:=p.m) rfl q he
  obtain ⟨S,h,f⟩ := d
  have c : Tests (fun _ => M 0 0) (M 0 0) := by
    obtain ⟨_,b⟩ := w.envelope 0 0 le_rfl
    exact ⟨⟨_,.of_forall fun _ => b⟩,fun _ _ => tendsto_const_nhds,fun _ => w.regular 0 0⟩
  have y := attachRead (H:=M 0) hp ha m (.of_forall w.fixed) w.moving h.early
  have y₀ := attachRead (H:=M 0) (M:=origin (M 0)) hp ha (fun _ => m 0)
    (.of_forall fun _ => w.fixed 0) c f.early
  refine ⟨.of_forall m,m 0,ExchangeLate.join hp ha m (m 0) (.of_forall w.fixed)
    w.moving (w.fixed 0) c h.early f.early,?_⟩
  intro v hv
  have hn := Attach.nz hv
  refine ⟨_,?_,ExchangeAbel.terminal hn (y.2 v) (y.2 (-v)) y.1 ?_⟩
  · obtain ⟨L,r,t⟩ := y₀.2 v
    obtain ⟨q,u⟩ := r.exists
    have j : ∀ᶠ z in pos0, L z = L q := r.mono fun _ z => tendsto_nhds_unique z u
    have i := tendsto_nhds_unique t (tendsto_const_nhds.congr' (j.mono fun _ u => u.symm))
    rw [i]
    exact u
  filter_upwards [self_mem_nhdsWithin] with q hq
  filter_upwards [self_mem_nhdsWithin] with e he
  exact ExchangeDirect.integrated_resolve hp ha hv hq
    (measure hp ha ⟨_,h,f⟩ w hv q he)
end MWZ.ExchangeCarrier
