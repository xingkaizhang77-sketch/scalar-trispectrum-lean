module
public import MWZ.ExchangeSurfaceProduct
public import MWZ.ExchangeSurfaceMix
public import MWZ.ExchangeCarrierMode
public import Clock.MeasuredTriangle
/-! Extend the initial and final surface calculation to quadratic
polynomial weights. Both variables have the same cutoffs until the SK
reading. Only one of the two hard frequencies is needed per term. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSurface
open ExchangeSurfaceMix Clock.Bulk.SK MWZ.Window MWZ.External
open MWZ.ExchangeCarrier (speed)
variable {F G : Cutoffs → Wave} {p : Model} {P : Bool → Wave} {r m t v : ℝ}
structure Cleared (G : Cutoffs → Wave) : Prop where
  integrable : ∀ w : Cutoffs, w.a ≤ w.b → IntervalIntegrable (G w) volume w.a w.b
  reads : Reads (fun w => ∫ x in w.a..w.b, G w x) 0

lemma Cleared.congr (h : Cleared F) (e : ∀ w : Cutoffs, ∀ x ∈ Icc w.a w.b, G w x = F w x) :
    Cleared G := by
  have j (w : Cutoffs) (hw : w.a ≤ w.b) (x : ℝ) (hx : x ∈ uIcc w.a w.b) :
      G w x = F w x := e w x (by rwa [uIcc_of_le hw] at hx)
  constructor
  · intro w hw
    refine (h.integrable w hw).congr ?_
    exact fun x hx => (j w hw x (uIoc_subset_uIcc hx)).symm
  exact reads_window h.reads fun w hw => intervalIntegral.integral_congr (j w hw)

lemma Cleared.add (h : Cleared F) (k : Cleared G) : Cleared (fun w x => F w x + G w x) := by
  refine ⟨fun w hw => (h.integrable w hw).add (k.integrable w hw),?_⟩
  have q := h.reads.add k.reads
  rw [zero_add] at q
  exact reads_window q fun w hw =>
    intervalIntegral.integral_add (h.integrable w hw) (k.integrable w hw)

lemma Cleared.scale (h : Cleared F) (k : ℂ) : Cleared (fun w x => k * F w x) := by
  refine ⟨fun w hw => (h.integrable w hw).const_mul _,?_⟩
  have q := h.reads.scale k
  rw [mul_zero] at q
  exact reads_window q fun _ _ => intervalIntegral.integral_const_mul _ _

lemma homogeneous {z w : ℂ} {s l : ℝ} {u du A B : Wave}
    (hz : 1/2≤z.re) (hx : z.re≤3/2 ∨ z.re=5/2) (hw : w.re=0)
    (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m≠0) (hr : 0<r)
    (hs : s^2=1) (hn : w+freq r s ≠ 0) (hn' : w-freq r s ≠ 0)
    (g : Early l (2 * freq r s) A) (y : Late B) :
    Cleared (fun c x => out z w u x * (A (-c.a) + B c.b)) := by
  constructor
  · intro c _
    have d := out_cont hz hw hu bd hm
    exact ((d.mono (show uIcc c.a c.b ⊆ Iic 0 from fun _ ht =>
        ht.2.trans (max_le c.ha.le c.hb.le))).intervalIntegrable).mul_const _
  exact reads_window (term hz hx hw hu bd hm hr hs hn hn' g y) fun _ _ =>
    intervalIntegral.integral_mul_const _ _

def defect (p : Model) (P : Bool → Wave) (V : Vacuum r m) (a : Bool)
    (c : Cutoffs) (x : ℝ) := Attach.lineMix p V c a x -
    conj (SoftRetarded.rescale r p.l (P (!a)) x)

lemma shifted (hp : Physical p P) (ha : p.α ≠ 0)
    (hr : 0<r) (ht : r<t) (V : Vacuum r m)
    (eq : V.u = BD.Schlafli.mode r m) (hv : m^2=p.m^2) (a : Bool)
    {z : ℂ} (hz : 1/2≤z.re) (hx : z.re≤3/2 ∨ z.re=5/2) :
    Cleared (fun c x => wave z (speed a*t) x / x * defect p P V a c x) := by
  have hm : m≠0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ)≠0)] at hv
    exact (pow_ne_zero _ (Action.mu_pos p.principal).ne') hv.symm
  obtain ⟨A,B,D,E,f,g,d,e,spl⟩ := ExchangeSurfaceMix.split_signed hp ha V eq hv a
  rw [show -I * 2 * r = 2 * freq r 1 by simp only [freq,ofReal_one];ring] at f
  rw [show I * 2 * r = 2 * freq r (-1) by simp only [freq,ofReal_neg,ofReal_one];ring] at g
  have hw : (speed a*t).re=0 := by cases a <;> simp [speed,Dyson.branchSign]
  have n : speed a*t + freq r 1 ≠ 0 ∧ speed a*t - freq r 1 ≠ 0 ∧
      speed a*t + freq r (-1) ≠ 0 ∧ speed a*t - freq r (-1) ≠ 0 := by
    cases a <;> refine ⟨?_,?_,?_,?_⟩ <;> intro b <;>
      have := congrArg Complex.im b <;> simp [speed,Dyson.branchSign,freq] at this <;> linarith
  have j := homogeneous hz hx hw V.free V.posData hm hr (by norm_num) n.1 n.2.1 f d
  have k := homogeneous hz hx hw V.negative V.negData hm hr (by norm_num) n.2.2.1 n.2.2.2 g e
  apply (j.add k).congr
  intro c x h
  rw [defect,spl c x (h.2.trans_lt c.hb)]
  simp only [out,mode]
  ring

lemma polynomial (hp : Physical p P) (ha : p.α ≠ 0)
    (hr : 0<r) (ht : r<t) (V : Vacuum r m)
    (eq : V.u = BD.Schlafli.mode r m) (hv : m^2=p.m^2) (a : Bool)
    (v : ℝ) (A B C : ℂ) :
    Cleared (fun c x => (A + B*x + C*(x:ℂ)^2) *
      (Bulk.power (Δ v) x * exp (speed a*t*x) / (x:ℂ)^2) * defect p P V a c x) := by
  have j := shifted hp ha hr ht V eq hv a (z:=Δ v-1) (by norm_num [Δ,ix])
    (.inl (by norm_num [Δ,ix]))
  have k := shifted hp ha hr ht V eq hv a (z:=Δ v) (by norm_num [Δ,ix])
    (.inl (by norm_num [Δ,ix]))
  have g := shifted hp ha hr ht V eq hv a (z:=Δ v+1) (by norm_num [Δ,ix])
    (.inr (by norm_num [Δ,ix]))
  apply (((j.scale (-A)).add (k.scale B)).add (g.scale (-C))).congr
  intro c x h
  have hn := ofReal_ne_zero.mpr (h.2.trans_lt c.hb).ne
  simp only [wave,Bulk.power,ofReal_neg,cpow_sub _ _ (neg_ne_zero.mpr hn),
    cpow_add _ _ (neg_ne_zero.mpr hn),cpow_one]
  field_simp

end MWZ.ExchangeSurface
