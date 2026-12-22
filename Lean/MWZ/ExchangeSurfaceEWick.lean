module
public import MWZ.ExchangeSurfaceERef
public import MWZ.ExchangeDirectFP
public import MWZ.ExchangeAbelReconstruct

/-! Graph (e), on the conserving moving triangle. The hard mixed
response is obtained by first evaluating the actual finite-window Wick
sum. The outer integral is still at positive soft momentum. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSurface
open MWZ.Window MWZ.External MWZ.ExchangeCarrier MWZ.ExchangeBox MWZ.Attach MWZ.Spectrum
open MWZ.ExchangeAbel
variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u₀ : Wave}
  {K : Mom} {r t u v q : ℝ} {X : ℝ → Mom}
  (h : EOM p g pot f u₀) (hp : Physical p P) (ha : p.α ≠ 0)
  (sh : Shape K r t u) (m : PhysicalPath X K) (a : Bool)

/-- Physical mixed line, before evaluation and before the soft limit. -/
def innerE (p : Model) (B : ℂ) (K : Mom) (a s : Bool) (q x : ℝ) (w : Cutoffs) :=
  rawHard w (fun j b y => Boxes.eTerm p B K s j ![a,b] ![x,y] q) true

def wickE (p : Model) (B : ℂ) (K : Mom) (a : Bool) (q e x : ℝ) :=
  InIn.damping e (-x) * (∑ s : Bool, limUnder SoftRetarded.endFilter (innerE p B K a s q x)) / (x:ℂ)^4

def readE (p : Model) (B : ℂ) (X : ℝ → Mom) (a : Bool) (q e : ℝ) :=
  ∫ x in Iio (0:ℝ), wickE p B (X q) a q e x

def EndsE (p : Model) (B : ℂ) (X : ℝ → Mom) (a : Bool) : Prop :=
  ∀ᶠ q in pos0,
    (∀ s x, x<0 → Tendsto (innerE p B (X q) a s q x) SoftRetarded.endFilter
      (𝓝 (limUnder SoftRetarded.endFilter (innerE p B (X q) a s q x)))) ∧
    ∀ e : ℝ, 0<e → Tendsto
      (fun w : ℝ × ℝ => ∫ x in w.1..w.2, wickE p B (X q) a q e x)
      Tilt.ends (𝓝 (readE p B X a q e))

lemma endpointE {B : ℂ} (k : InnerAt p B K q) (a s : Bool) {x : ℝ} (hx : x<0) :
    Tendsto (innerE p B K a s q x) SoftRetarded.endFilter
      (𝓝 (pairBase p K s a x * Triad.centered p a x q * rawLimit p (K 2) a x)) :=
  (k.1 s a x hx).2.1

include h hp ha sh m
lemma wick_ready :
    ∀ᶠ q in pos0, InnerAt p (f 0) (X q) q ∧
      ∀ e : ℝ, wickE p (f 0) (X q) a q e =ᵐ[volume.restrict (Iio (0:ℝ))]
        fun x => eWeight p P a (X q) e x * Triad.centered p a x q := by
  obtain ⟨_,_,j⟩ := controls sh m.1
  filter_upwards [j,self_mem_nhdsWithin] with q b hq
  have h₀ := b.lo.trans_le b.x.1
  have h₁ := b.lo.trans_le b.y.1
  have h₂ := b.lo.trans_le b.z.1
  have z := innerAt h hp ha hq b.link h₁ h₂ b.moved
  refine ⟨z,?_⟩
  intro e
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  have := SoftRetarded.path_limit.neBot
  rw [wickE,Fintype.sum_bool,(endpointE z _ _ hx).limUnder_eq,(endpointE z _ _ hx).limUnder_eq,
    ExchangeCarrier.density hp a h₀ h₁ h₂ e hx,Fintype.sum_bool]
  ring

lemma finishes : EndsE p (f 0) X a ∧ ∀ᶠ q in pos0, ∀ e : ℝ,
    readE p (f 0) X a q e = unexpanded p a (fun s => eWeight p P a (X s)) q e := by
  have j := wick_ready h hp ha sh m a
  refine ⟨?_,j.mono fun _ i e => integral_congr_ae (i.2 e)⟩
  filter_upwards [j,(physicalE hp ha a sh m).integrable,self_mem_nhdsWithin] with q w i hq
  have := SoftRetarded.path_limit.neBot
  refine ⟨?_,fun e he => ExchangeDirect.release_on (((i e he).1 q hq).congr (w.2 e).symm)⟩
  intro s x hx
  have t := endpointE w.1 a s hx
  rw [t.limUnder_eq]
  exact t

omit h hp ha sh m in
lemma absorb {F G : ℝ → ℝ → ℂ} {A : ℂ} (e : ∀ᶠ q in pos0, ∀ d : ℝ, G q d = F q d)
    (k : Terminal F v A) : Terminal G v A := by
  have t := e.mono fun _ l => funext l
  refine ⟨?_,?_⟩
  · filter_upwards [t,k.1] with q hq tq
    rw [hq]
    exact tq
  apply k.2.congr'
  filter_upwards [t,(shrink (show 0<Triad.dilation v from Real.exp_pos _)).eventually t] with q hq e
  rw [Triad.sample,Triad.sample,hq,e]

theorem physical_readE (hv : v^2=p.m^2) :
    ∃ A : ℂ, EndsE p (f 0) X a ∧ Terminal (readE p (f 0) X a) v A ∧
      SK.Reads (fun w => ∫ x in w.a..w.b, planeE p P v r t u a x) (Attach.norm p * A) := by
  obtain ⟨A,t,s⟩ := (physicalE hp ha a sh m).terminal v hv
  obtain ⟨l,j⟩ := finishes h hp ha sh m a
  exact ⟨A,l,absorb j s,reference_E hp ha sh a m t⟩

end MWZ.ExchangeSurface
