module
public import MWZ.ExchangeRealTrees
public import MWZ.SectorSoft
/-! Propagate both estimates through the angular and phase projections at
six physical momenta, keeping the two time windows independent of momentum. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeReal
open MWZ.Window MWZ.Probe MWZ.Moving MWZ.Spectrum
open MWZ.Switch (Sampling next)

def Admissible (F : ℝ → ℝ → Cutoffs → ℂ) :=
  ∃ C : ℝ, 0≤C ∧ ∀ᶠ s in pos0, ∀ e : ℝ, 0<e → e≤1 →
    (∀ w, ‖F s e w‖ ≤ C*Tilt.rate s e) ∧
    ∀ w v, w.a = v.a → -1≤w.b → w.b≤v.b →
      ‖F s e w - F s e v‖ ≤ C*Tilt.rate s e*(-w.b)^((1:ℝ)/8)

variable {F G : ℝ → ℝ → Cutoffs → ℂ}

lemma Admissible.add (u : Admissible F) (v : Admissible G) :
    Admissible (fun s e w => F s e w + G s e w) := by
  obtain ⟨C,c,h⟩ := u
  obtain ⟨D,d,k⟩ := v
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,k] with s a b
  intro e he le
  obtain ⟨u₁,u₂⟩ := a e he le
  obtain ⟨v₁,v₂⟩ := b e he le
  rw [add_mul]
  refine ⟨fun w => (norm_add_le _ _).trans (add_le_add (u₁ w) (v₁ w)),?_⟩
  intro w x hw hx h'
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (u₂ w x hw hx h') (v₂ w x hw hx h'))

lemma Admissible.mul (u : Admissible F) (z : ℂ) :
    Admissible (fun s e w => z * F s e w) := by
  obtain ⟨C,c,h⟩ := u
  refine ⟨‖z‖*C,by positivity,?_⟩
  filter_upwards [h] with s a
  intro e he le
  obtain ⟨u₁,u₂⟩ := a e he le
  rw [mul_assoc]
  constructor
  · intro w
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (u₁ w) (norm_nonneg _)
  · intro w x hw hx h'
    rw [← mul_sub,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (u₂ w x hw hx h') (norm_nonneg _)

lemma Admissible.congr (u : Admissible F)
    (h : ∀ᶠ s in pos0, ∀ e w, F s e w = G s e w) : Admissible G := by
  obtain ⟨C,c,g⟩ := u
  refine ⟨C,c,?_⟩
  filter_upwards [h,g] with s a b
  rw [← show F s = G s from funext fun _ => funext (a _)]
  exact b

variable (p : Model) {X : ℝ → Mom} {Y : ℝ → MWZ.Late.Legs}
    {a d D : ℝ} (H : Family Y X a d D)

include H
lemma one_sample {f : ℝ → ℝ} (z : Sampling f) :
    Admissible (fun s e w => Tilt.error p (X (f s)) (f s) e w) := by
  obtain ⟨C,c,t⟩ := uniform p H.lower H.upper
  obtain ⟨D',d',u⟩ := Tilt.uniform p H.lower H.upper
  obtain ⟨r,b⟩ := z.relative
  refine ⟨max C D' * r^2,by positivity,?_⟩
  filter_upwards [z.soft.eventually (Tilt.physical H),z.soft.eventually self_mem_nhdsWithin] with s l hf
  intro e he le
  have q : max C D' * r^2 * Tilt.rate s e = max C D' * Tilt.rate (f s) e := by
    rw [b s,Tilt.rate,Tilt.rate];ring
  rw [q]
  have pos := Tilt.rate_pos (f s) he
  have h := t _ he le _ (mem_Ioi.mp hf) _ l.1 l.2.1 l.2.2
  have j := u _ he le _ (mem_Ioi.mp hf) _ l.1 l.2.1 l.2.2
  refine ⟨(j.mono (mul_le_mul_of_nonneg_right (le_max_right C D') pos)).finite,?_⟩
  intro w v hw hx hv
  have i := (h.mono (mul_le_mul_of_nonneg_right (le_max_left C D') pos)).finite
    (-w.b) (-v.b) (neg_pos.mpr v.hb) (neg_le_neg hv) (by linarith) w.a
  rw [neg_neg,neg_neg,Tilt.sampled,Tilt.sampled,
    dite_eq_left (show (w.a,w.b).1<0 ∧ (w.a,w.b).2<0 from ⟨w.ha,w.hb⟩),
    dite_eq_left (show (w.a,v.b).1<0 ∧ (w.a,v.b).2<0 from ⟨w.ha,v.hb⟩)] at i
  rcases w with ⟨wa,wb,wh,wh'⟩
  rcases v with ⟨va,vb,vh,vh'⟩
  change wa=va at hw
  subst va
  exact i

lemma three {f : ℝ → ℝ} (z : Sampling f) :
    Admissible (fun s e w => Sample.read w p e 0 X (f s) -
      Sample.together w p e 0 (X 0) (f s)) := by
  have u := next (next z p.m) p.m
  have v := next (next u p.m) p.m
  have t := (((one_sample p H v).add ((one_sample p H u).mul
    (-((gain p.m:ℂ)^2+(gain p.m:ℂ)^4)))).add
      ((one_sample p H z).mul ((gain p.m:ℂ)^6))).mul (den p.m)⁻¹
  apply t.congr
  filter_upwards [z.soft.eventually (nearby p.m (data H)),z.soft.eventually self_mem_nhdsWithin]
    with s m n
  intro e w
  rw [Sample.exact_difference _ _ _ _ (show 0 < f s from n) H.lower H.refband
    (by rw [H.zero.1,H.zero.2,add_zero])
    (fun t ht => (m t (List.mem_append_left _ ht)).2.2.2.2)]
  simp only [samples,period,Sample.error,Sample.same,Tilt.error]
  ring

lemma projected (b : Bool) :
    Admissible (fun s e w => Sample.channelPart w p e 0 X s b -
      (if b then Sample.bothSoft w p e 0 (X 0) s else Sample.independent w p e 0 (X 0))) := by
  have j : Sampling (fun s => s) := ⟨tendsto_id,1,fun x => (mul_one x).symm⟩
  have v := ((three p H j).add ((three p H (next j p.m)).mul (if b then (-1:ℂ) else 1))).mul (2:ℂ)⁻¹
  apply v.congr
  filter_upwards [self_mem_nhdsWithin] with s hs
  intro e w
  rw [Sample.channelPart,Sample.roll _ _ _ _ (show 0 < s from hs),Sample.initial]
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> ring
end MWZ.ExchangeReal
