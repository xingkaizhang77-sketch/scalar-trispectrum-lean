module
public import MWZ.ExchangeGradient

/-! Stability of the full-time estimates under hard coefficients
depending on the moving external momenta. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeGradient
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.ExchangeAbel MWZ.ExchangeLate
open Clock.Bulk.SoftRetarded (softError)

def eval (H U : Wave) := ∫ x in Iio (0:ℝ), H x * U x

def contract (p : Model) (P : Bool → Wave) (a : Bool) (q : ℝ) := softError p.l p.m p.c (P a) q

structure Good (p : Model) (P : Bool → Wave) (a : Bool) (M : ℝ → ℝ → Wave) (H : ℝ → Wave) : Prop where
  moving : ∀ q e : ℝ, 0<e → IntegrableOn (fun x => M q e x * Bulk.power (3/2) x) (Iio 0)
  fixed : ∀ e : ℝ, 0<e → IntegrableOn (fun x => H e x * Bulk.power (3/2) x) (Iio 0)
  error : Reads (fun q e => eval (M q e) (contract p P a q)) 0
  coeff : ∀ w, ∃ A : ℂ, Reads (fun q e => eval (M q e) (Attach.wave p w)) A ∧
    Tendsto (fun e => eval (H e) (Attach.wave p w)) pos0 (𝓝 A)

variable {p : Model} {P : Bool → Wave} {a : Bool} {n : ℕ} {k : ℂ} {K : Wave}
  {M M' : ℝ → ℝ → Wave} {H H' : ℝ → Wave}

lemma good (hp : Physical p P) (ha : p.α ≠ 0) (pr : Prepared p P) (a : Bool)
    (hn : 2≤n) (hK : ∀ q, (K q).re=0) (d : Tendsto K pos0 (𝓝 k)) (hk : k ≠ 0)
    (hi : k.re=0) :
    Good p P a (fun q => test p n (K q)) (test p n k) := by
  have i := attachRead (H:=test p n k) hp ha
    (fun q _ he => ExchangeDirect.full hp ha rfl a (integrable p hn (hK q) he))
    (.of_forall fun q => tests p hn (K:=fun _ => K q) (fun _ => hK q)
      tendsto_const_nhds epsMoves epsSign)
    (tests p hn hK d tendsto_const_nhds (.of_forall fun _ => le_rfl))
    (early_term hp pr a n hK d hk)
  have j := attachRead (H:=test p n k) (M:=fun _ => test p n k) hp ha
    (fun _ _ he => ExchangeDirect.full hp ha rfl a (integrable p hn hi he))
    (.of_forall fun _ => tests p hn (fun _ => hi) tendsto_const_nhds epsMoves epsSign)
    (tests p hn (fun _ => hi) tendsto_const_nhds tendsto_const_nhds (.of_forall fun _ => le_rfl))
    (early_term hp pr a n (fun _ => hi) tendsto_const_nhds hk)
  refine ⟨fun q _ he => integrable p hn (hK q) he,fun _ he => integrable p hn hi he,
    i.1,fun w => ⟨_,i.2 w,?_⟩⟩
  obtain ⟨L,u,v⟩ := j.2 w
  obtain ⟨q,g⟩ := u.exists
  exact (show L q = _ from tendsto_nhds_unique (tendsto_const_nhds.congr'
    (u.mono fun _ h => tendsto_nhds_unique g h)) v) ▸ g

lemma Good.scale (h : Good p P a M H) (d : Tendsto K pos0 (𝓝 k)) :
    Good p P a (fun q e x => K q * M q e x) (fun e x => k * H e x) := by
  refine ⟨?_,?_,?_,fun w => ?_⟩
  · intro q e he
    simp_rw [mul_assoc]
    exact (h.moving q e he).const_mul _
  · intro e he
    simp_rw [mul_assoc]
    exact (h.fixed e he).const_mul _
  · have z := (frozen d).mul h.error
    rw [mul_zero] at z
    simpa only [eval,mul_assoc,integral_const_mul] using z
  obtain ⟨A,t,b⟩ := h.coeff w
  refine ⟨k*A,?_,?_⟩
  · simpa only [eval,mul_assoc,integral_const_mul] using (frozen d).mul t
  simpa only [eval,mul_assoc,integral_const_mul] using b.const_mul k

lemma Good.add (hp : Physical p P) (ha : p.α ≠ 0) (h : Good p P a M H)
    (j : Good p P a M' H') :
    Good p P a (fun q e x => M q e x + M' q e x) (fun e x => H e x + H' e x) := by
  have join {u v z : Wave}
      (i₁ : IntegrableOn (fun x => u x * z x) (Iio 0))
      (i₂ : IntegrableOn (fun x => v x * z x) (Iio 0)) :
      eval u z + eval v z = eval (fun x => u x + v x) z := by
    simp only [eval,add_mul,integral_add i₁ i₂]
  refine ⟨?_,?_,?_,fun w => ?_⟩
  · intro q e he
    simp_rw [add_mul]; exact (h.moving q e he).add (j.moving q e he)
  · intro e he
    simp_rw [add_mul]; exact (h.fixed e he).add (j.fixed e he)
  · have z := h.error.add j.error
    rw [zero_add] at z
    apply z.congr
    filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [self_mem_nhdsWithin] with e he
    exact join (error_integrable hp ha hq (ExchangeDirect.full hp ha rfl a (h.moving q e he)))
      (error_integrable hp ha hq (ExchangeDirect.full hp ha rfl a (j.moving q e he)))
  obtain ⟨A,t,b⟩ := h.coeff w
  obtain ⟨B,u,c⟩ := j.coeff w
  refine ⟨A+B,(t.add u).congr ?_,(b.add c).congr' ?_⟩
  · filter_upwards with q
    filter_upwards [self_mem_nhdsWithin] with e he
    exact join ((ExchangeDirect.full hp ha rfl a (h.moving q e he)).2.1 w)
      ((ExchangeDirect.full hp ha rfl a (j.moving q e he)).2.1 w)
  filter_upwards [self_mem_nhdsWithin] with e he
  exact join ((ExchangeDirect.full hp ha rfl a (h.fixed e he)).2.1 w)
    ((ExchangeDirect.full hp ha rfl a (j.fixed e he)).2.1 w)

end MWZ.ExchangeGradient
