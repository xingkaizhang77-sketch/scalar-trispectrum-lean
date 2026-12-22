module
public import MWZ.OrdersInner
public import MWZ.OrdersDirect
public import MWZ.GeneralBEndpoints

/-! The outer switch is kept fixed while integrating the charged source
with its own switch. Both connections and all cyclic placements are included. -/
open Complex Filter MeasureTheory Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders.B
open MWZ.Spectrum MWZ.Triad MWZ.Window MWZ.External SoftRetarded
open MWZ.ExchangeBox MWZ.ExchangeSurface MWZ.ExchangeCharged MWZ.ExchangeCarrier
open MWZ.GeneralB
open MWZ.Attach (cycle)
variable {p : Model} {P : Bool → Wave} {q : ℝ} {K : Mom} {B : ℂ}
  {g : Action.Grad} {pot f u : Wave} {D : Central.Data}
  (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0)

def kernel (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool) (e x : ℝ) :=
  ExchangeCharged.physical p (fun _ => K) o a q e x * centered p a x q

def sourceCut (p : Model) (B : ℂ) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool)
    (e x : ℝ) : Field := fun b w => ∫ y in w.1..w.2,
      ExchangeCharged.measure p B K o a q e x b y

def outer (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool) : Field :=
  fun e w => ∫ t in w.1..w.2, kernel p K q o a e t

def neutral (p : Model) (B : ℂ) (K : Mom) (q : ℝ) (a : Bool) : Field :=
  fun e w => ∫ t in w.1..w.2, ExchangeSurface.wickE p B K a q e t

def Charged (p : Model) (B : ℂ) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool) : Prop :=
  (∀ e x, x<0 → Proven (sourceCut p B K q o a e x) (kernel p K q o a e x)) ∧
  Proven (outer p K q o a)
    (limUnder pos0 (unexpanded p a (ExchangeCharged.physical p (fun _ => K) o a) q))

lemma charged {o : Option Bool} {a : Bool} (hq : 0<q)
    (c : CurrentAt p B K q o a) : Charged p B K q o a := by
  constructor
  · intro e x hx
    obtain ⟨j,t⟩ := c.inner e x hx
    have w (b) := integral_Iic_eq_integral_Iio (μ:=volume) (x:=(0:ℝ))
      (f:=ExchangeCharged.measure p B K o a q e x b)
    simp_rw [w] at t
    apply ordinary (W:=ExchangeCharged.measure p B K o a q e x)
      _ (fun _ hb => (j _ hb).mono_set Iio_subset_Iic_self) t
    intro b y hy
    simp only [ExchangeCharged.measure,abs_of_neg hy,damp_zero,one_mul]
    ring
  apply ordinary (W:=kernel p K q o a) _ (fun _ he => (c.outer _ he).1 q hq) c.value
  intro e t _
  simp only [kernel,ExchangeCharged.physical,ExchangeCharged.weight,damp_zero,one_mul]
  ring

structure All (p : Model) (B : ℂ) (K : Mom) (q : ℝ) : Prop where
  lines : Branches p B K q
  currents : ∀ o a, Charged p B K q o a
  other : ∀ a, Proven (neutral p B K q a) (limUnder pos0 (readE p B (fun _ => K) a q))

structure Inspection (p : Model) (B : ℂ) (K : Mom) (q : ℝ) : Prop where
  first : All p B K q
  second : All p B (cycle K) q
  third : All p B (cycle (cycle K)) q
  direct : Proven (fun e => ExchangeDirect.partialD p B (fun _ => cycle (cycle K)) e q)
    (limUnder pos0 (fun e => ExchangeDirect.released p B (fun _ => cycle (cycle K)) e q))

variable {X : ℝ → Mom} {s : ℝ → Vec} {r t i : ℝ}
include h hp ha in
theorem single (sh : Attach.Shape K r t i) (m : PhysicalPath X K) :
    ∀ᶠ q in pos0, HardAt p (f 0) (X q) q → All p (f 0) (X q) q := by
  obtain ⟨_,_,w⟩ := controls sh m.1
  have j := eventually_all.mpr (fun a => wick_ready h hp ha sh m a)
  have k := eventually_all.mpr (fun a => (physicalE hp ha a sh m).integrable)
  filter_upwards [w,j,k,self_mem_nhdsWithin] with q b l r hq g
  refine ⟨inner (l true).1 (b.lo.trans_le b.y.1) (b.lo.trans_le b.z.1),
    fun o a => charged hq (g.charged o a),fun a => ?_⟩
  apply ordinary (W:=ExchangeSurface.wickE p (f 0) (X q) a q) _ _ (g.neutral a).value
  · intro e t _
    simp only [ExchangeSurface.wickE,damp_zero,one_mul]
    ring
  intro e he
  exact (((r a e he).1 q hq).congr ((l a).2 e).symm)

theorem all (v : General.Inputs D p g pot) (ha : p.α ≠ 0) (hl : 0<p.l)
    (c : Path D X s) : ∀ᶠ q in pos0, Inspection p p.BG (frame X s q) q := by
  obtain ⟨f,u,h,bg,_⟩ := v.built.tree.background
  obtain ⟨P,hp⟩ := External.produce p hl
  have aux : ∀ᶠ q in pos0, EndsAt p (frame X s q) q → Inspection p p.BG (frame X s q) q := by
    apply c.transfer (F:=fun Y q => EndsAt p (Y q) q → Inspection p p.BG (Y q) q)
    · intro A B q e; rw [e]; exact id
    intro K Y k y
    obtain ⟨_,_,w⟩ := controls k.1.U y.rotate.rotate.1
    filter_upwards [w,single h hp ha k.1.R y,single h hp ha k.1.T y.rotate,
      single h hp ha k.1.U y.rotate.rotate,self_mem_nhdsWithin] with q b a d j hq e
    rw [bg] at a d j
    refine ⟨a e.first,d e.second,j e.third,?_⟩
    have w := e.direct.value
    rw [← bg] at w ⊢
    exact
      appendixD h hp ha hq (b.lo.trans_le b.x.1) (b.lo.trans_le b.y.1)
        (b.lo.trans_le b.z.1) w
  exact (aux.and (endpoints v ha hl c)).mono fun _ h => h.1 h.2
end MWZ.Orders.B
