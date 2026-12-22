module
public import MWZ.BDOrderALink

/-! Every limit is taken at the same conserved exterior quartet. The
convergence of the auxiliary test in 'projection' identifies the real
subtraction by a contour calculation. No auxiliary test occurs in 'bare'
or 'held'. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA
open MWZ.Window MWZ.Spectrum MWZ.General.Protocol
open MWZ.ExchangeDiff (surface closing)
open MWZ.Sector (clip shrink)
set_option maxHeartbeats 1000000

structure Comparison (p : Model) (K : Mom) (s θ : ℝ) : Prop where
  actual : K 0+K 1+(K 2+K 3)=0 ∧ mag (K 0+K 1)=s ∧ 0<s
  physical : General.Fixed p K s
  finiteReturn : Return p K s θ
  finitePart : Same p K s
  ordered : ∀ w, General.ordered w p K = General.rest w p K ∧
    General.reference w p K s 0 = two (windowed w) p K s + General.rest w p K ∧
    ∀ e x, corrections w p K s e x = two (switched e x) p K s - General.reference w p K s e
  opening : ∀ w e, 0≤e → Tendsto (contour w p K θ s e) atBot (𝓝 (full w p K θ s e))
  switchedInput : ∀ w e, 0<e →
    Tendsto (fun y => General.original (clip w y) p K e) atBot (𝓝 (full w p K θ s e))
  noSwitch : ∀ x, 0<x → x≤1 →
    Tendsto (axis (surface x) p K) pos0 (𝓝 (full (surface x) p K θ s 0)) ∧
    Tendsto (full (surface x) p K θ s) pos0 (𝓝 (full (surface x) p K θ s 0))
  subtract : ∀ x, 0<x → x≤1 →
    (∀ e, 0<e → e≤1 → Tendsto (fun y => General.reference (clip (surface x) y) p K s e)
      atBot (𝓝 (subtraction (surface x) p K s e))) ∧
    Tendsto (subtraction (surface x) p K s) pos0 (𝓝 (anchor (surface x) p K s))
  projection : ∀ x, 0<x → x≤1 →
    (∀ᶠ n in atTop, Tendsto (contour (surface x) p K θ (shrink p.m s n) 0) atBot
      (𝓝 (full (surface x) p K θ (shrink p.m s n) 0))) ∧
    Tendsto (fun n => full (surface x) p K θ (shrink p.m s n) 0) atTop
      (𝓝 (anchor (surface x) p K s))
  equalRem : ∀ x, 0<x → x≤1 → residual p K θ s x = GeneralDiff.R p K s 0 x
  closes : Tendsto (residual p K θ s) pos0 (𝓝 (GeneralDiff.value p K s))
  sameLate : ∀ e x, Tendsto (bare p K θ s e x) atBot
    (𝓝 (residual p K θ s x + General.atEnds p K s e x))
  undamped : Evaluates (pastValue (bare p K θ s)) (General.read p K s)
  matched : ∀ e, 0<e → ∀ x,
    Tendsto (fun y => held p K θ s e x y - fromTree (clip (surface x) y) p K s e x)
      atBot (𝓝 0)
  regulated : ∃ L : Wave, (∀ᶠ e in pos0,
       (∀ x, 0<x → Tendsto (held p K θ s e x) atBot (𝓝 (General.stage p K s e x))) ∧
       Tendsto (pastValue (held p K θ s) e) pos0 (𝓝 (L e))) ∧
      Tendsto L pos0 (𝓝 (General.read p K s))
  result : signal p K θ s = General.read p K s ∧ read (held p K θ s) = General.read p K s

variable {d D k l s θ : ℝ} {K : Mom} {p : Model} {X : ℝ → Mom}

theorem fixed (hθ : Pure.Allowed θ θ)
    (hd : 0<d) (hD : 0<D) (cfg : GeneralDiff.Config d D K)
    (hs : 0<s) (sm : s≤d/4) (small : s≤1)
    (eq : mag (K 0+K 1) = s)
    (f : General.Fixed p K s)
    (late : Tendsto (GeneralDiff.late p K s) pos0 (𝓝 (GeneralDiff.value p K s))) :
    Comparison p K s θ := by
  have u := cfg.legal hd
  have r := General.recover_at hd cfg eq f
  have t := General.Protocol.same (u 0 (by decide)) (u 1 (by decide))
    (u 2 (by decide)) (u 3 (by decide)) r
  have H := held_limit hθ hd cfg hs sm eq f r t
  have B := bare_limit hθ hd hD cfg hs sm f small late
  refine ⟨⟨cfg.2.1,eq,hs⟩,f,returned hθ hd cfg hs sm eq f t,t,fun w => ⟨GeneralOrder.classified w p hd cfg,exact_rest r t w⟩,
    fun w _ he => past w hθ hd cfg hs sm p he,
    fun w _ he => axis_past w hθ hd cfg hs sm eq f he,?_,?_,?_,
    fun _ hx lx => same_surface hθ hd hD cfg hs sm p hx lx,
    close hd hD cfg hs sm small late hθ,bare_past hθ hd cfg hs sm p,
    B.1,fun _ he x => after_reduction hθ hd cfg hs sm eq f r t he x,
    H.1,B.2,H.2⟩
  · intro x hx lx
    have y : -1 ≤ (surface x).b := by rw [closing hx];linarith
    exact ⟨axis_limit _ hθ hd cfg hs sm eq f y,off _ hθ hd cfg hs sm p y⟩
  · intro x hx lx
    constructor
    · intro e he le
      rw [ref_value _ hθ hd hD cfg hs sm p he le]
      exact ref_past _ hθ hd hD cfg hs sm p he le
    · have z := ref_off hθ hd hD cfg hs sm p hx lx
      rw [anchor,z.limUnder_eq]
      exact z
  · intro x hx lx
    exact ⟨probe_past hθ hd cfg hs p _ le_rfl,contour_anchor hθ hd hD cfg hs sm p hx lx⟩

theorem along (hk : 0<k) (hl : 0<l) (path : General.Path k l X)
    (z : General.Result p k l X) :
    ∀ᶠ s in pos0, ∀ θ, 0<θ → θ≤1 → Comparison p (X s) s θ := by
  obtain ⟨d,D,hd,hD,c⟩ := path.band hk hl
  obtain ⟨u,_⟩ := GeneralDiff.ready p hd hD X c
  filter_upwards [path.physical,c,Ioo_mem_nhdsGT one_pos,
    Ioo_mem_nhdsGT (by positivity : 0<d/4),z.orderedEnds,u] with s h m g y f j
  intro θ ht le
  exact fixed (Pure.allowed ht le) hd hD m y.1 y.2.le g.2.le h.2 f j.2

end MWZ.BDOrderA
