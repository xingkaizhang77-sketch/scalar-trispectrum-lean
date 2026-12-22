module
public import MWZ.ExchangeSingleFinal
public import MWZ.ExchangeSqueezedPathCombined
public import MWZ.ExchangeDirectAbel
public import MWZ.ExchangeBoxInnerWick
public import MWZ.ExchangeArmTerminal
public import MWZ.ExchangeOrderedEnds
public import MWZ.ExchangeAbelDE
public import MWZ.ExchangeSqueezedPathAll
public import MWZ.ExchangeSqueezedPathLate
public import MWZ.ExchangeArmFP
public import MWZ.ExchangeDirectPlaced
public import MWZ.CentralLarge
public import MWZ.ExchangePast
public import MWZ.ExchangeAll
public import MWZ.ExchangeArmWick
public import MWZ.ExchangeFP
public import MWZ.ExchangeBoxConserving
public import MWZ.ExchangeSqueezedPath

/-! Joint certificates. The unregulated BD past and the two-sided
integrable estimates are distinct and their quantifiers are explicit.
The finite-parameter verification and the scaling theorem use the
same model and hard scales throughout. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Exchange
open MWZ.Window MWZ.Spectrum

variable (D : Central.Data) (p : Model) (g : Action.Grad) (pot : Wave)

def BothEnds (K : ℝ → Mom) : Prop :=
  (∀ᶠ s in pos0, ∀ e : ℝ, 0<e → e≤1 →
    Tendsto (Tilt.sampled (Exchange.error p (K s) s e)) Tilt.ends
      (𝓝 (Exchange.released p K s e))) ∧
  (∀ e : ℝ, 0<e → e≤1 →
    Tendsto (fun s => Exchange.released p K s e) pos0 (𝓝 0)) ∧
  Tendsto (fun s : ℝ => Exchange.released p K s (s^((1:ℝ)/24))) pos0 (𝓝 0)

theorem both_ends {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d r : ℝ}
    (H : Probe.Family Y X a d r) : BothEnds p X := by
  have u := Tilt.physical H
  refine ⟨?_,?_,?_⟩
  · filter_upwards [u,self_mem_nhdsWithin] with s b hs
    exact fun e he le => valid p X s hs e he le b.1 b.2.1 b.2.2 H.lower H.upper
  · intro e he le
    have z : Tendsto (fun s => Tilt.rate s e) pos0 (𝓝 0) := by
      simpa only [Tilt.rate,id_eq,pos0,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] using
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := (0:ℝ)))).pow 2).div_const (e^23)
    exact (simultaneous p H.lower H.upper X (fun _ => e) u (.of_forall fun _ => ⟨he,le⟩) z).2
  · exact (simultaneous p H.lower H.upper X _ u
      ((Tilt.diagonal_rate.1.eventually (Ioo_mem_nhdsGT one_pos)).mono fun _ v => ⟨v.1,v.2.le⟩)
      Tilt.diagonal_rate.2).2

def PastOnly : Prop :=
  ∀ (w : Cutoffs) (θ : ℝ), Pure.Allowed θ θ → ∀ u : Bool,
    (∀ᶠ s in pos0, Tendsto (fun x =>
      (Pure.group w θ p D.k D.t s 0 x + (if u then -1 else 1) *
        Pure.group w θ p D.k D.t (Moving.shift p.m s) 0 x)/2) atBot
        (𝓝 (physical w θ p D.k D.t u s))) ∧
    (∀ s : ℝ, 0<s → Tendsto (fun e => Sector.target w p D.k D.t e 0 s u) pos0
      (𝓝 (baseTerm w p D.k D.t u s))) ∧
    Tendsto (fun s => physical w θ p D.k D.t u s - baseTerm w p D.k D.t u s) pos0 (𝓝 0)

def Reference : Prop :=
  (∀ a b k : ℝ, a<0 → b<0 → 0<k →
    (∫ t in a..b, ExchangeReference.ref p k t) =
      ExchangeReference.factor p k * ∫ t in k*a..k*b, ExchangeReference.ref p 1 t) ∧
  (∀ (v : ℝ) (c d : ℂ), v ≠ 0 →
    Tendsto (Triad.sample v (ExchangeReference.contact p c d)) pos0 (𝓝 0)) ∧
  (∀ k : ℝ, 0<k → Tendsto (ExchangeReference.finite p k) Tilt.ends
    (𝓝 (ExchangeReference.contact p (ExchangeReference.constant p) (ExchangeReference.residue p) k))) ∧
  ∀ v : ℝ, v ≠ 0 → Tendsto (Triad.sample v (ExchangeReference.readout p)) pos0 (𝓝 0)

structure Verified : Prop where
  tree : Central.Verified D p g pot
  collapsed : BothEnds p (Probe.Geometry.quad D.k D.t)
  collapsedOrder : ExchangeDiff.PhysicalOrder p D.k D.t
  collapsedRead : ExchangeDiff.Restored p D.k D.t
  collapsedEnds : ExchangeDiff.OrderedEnds p D.k D.t
  softMoments : ∀ P, External.Physical p P → ExchangeAbel.Prepared p P
  weightedMoments : ∀ P, External.Physical p P → ∀ z : ℂ, z.re=0 → ExchangeAbel.General p P z
  squeezedAll : ExchangeSqueezed.AllPaths D p
  directLate : ExchangeLate.Both p
  ray : PastOnly D p
  contact : Reference p
  externalPast : ExchangeBox.AllPast p p.BG
  externalEnds : ExchangeBox.AllEnds p p.BG
  squeezedEnds : ExchangeArm.AllEnds p p.BG
  externalConserving : ExchangeBox.Conserving D p p.BG
  squeezedConserving : ExchangeSqueezed.Verified D p
  squeezedPaths : ExchangeSqueezed.AllMovingEnds p p.BG
  squeezedFinite : ExchangeArm.MovingDirect p p.BG
  externalFinite : ∀ (K : Mom) (i j k v : ℝ), Attach.Triplet K i j k → i+j+k=1 → v^2=p.m^2 →
    ∀ X, ExchangeBox.PhysicalPath X K → ExchangeDirect.Placed p p.BG K v i j k X

  innerLines : ExchangeBox.InnerPaths D p
  externalOrder : ∀ (K : Mom) (i j k v : ℝ), Attach.Triplet K i j k → i+j+k=1 → v^2=p.m^2 →
    ∀ X, ExchangeBox.PhysicalPath X K → ExchangeDirect.OrderedD p p.BG K v i j k X
  squeezedOrder : ∀ (R : ℝ) (i j s : ℝ → Vec), 0<R → ExchangeSqueezed.Moving R i j s →
    ∀ v : ℝ, v^2=p.m^2 → ExchangeArm.OrderedDirect p p.BG i j s R v
  squeezedGradient : ∀ (R : ℝ) (i j s : ℝ → Vec), 0<R → ExchangeSqueezed.Moving R i j s →
    ∀ v : ℝ, v^2=p.m^2 → ExchangeGradient.Ordered p p.BG i j s R v
  squeezedRead : ∀ (R : ℝ) (i j s : ℝ → Vec), 0<R → ExchangeSqueezed.Moving R i j s →
    ExchangeGradient.Combined p p.BG i j s (ExchangeSqueezed.integratedU p p.BG i j s) R
  singleRead : ∀ (K : Mom) (X : ℝ → Mom), Central.route D K → ExchangeBox.PhysicalPath X K →
    ExchangeSingle.Combined D p p.BG K X

theorem verify (hg : g 0 = -1) (ha : p.α ≠ 0) (hl : 0<p.l) : Verified D p g pot := by
  have t := Central.verify D p g pot hg ha hl
  obtain ⟨f,v,h,bg,_⟩ := t.background
  obtain ⟨_,H,_⟩ := t.exchange
  obtain ⟨P,hp⟩ := External.produce p hl
  refine ⟨t,both_ends p H,ExchangeDiff.order p D.hk D.ht,
    ExchangeDiff.restored p D.hk D.ht ha hl,ExchangeDiff.orderedEnds p D.hk D.ht ha hl,
    fun _ hp => ExchangeAbel.prepared hp ha,
    fun _ hp => ExchangeAbel.generalized hp ha,
    ExchangeSqueezed.all_paths D p t hl,
    ExchangeLate.both ha hl,?_,?_,?_,?_,?_,?_,ExchangeSqueezed.verify D p t hl,?_,?_,?_,ExchangeBox.innerPaths D h hp ha bg,?_,?_,?_,?_,?_⟩
  · intro w θ hθ u
    obtain ⟨_,_,_,b⟩ := transfer w hθ p D.hk D.ht u
    exact ⟨physical_past w hθ p D.hk D.ht u,fun s hs => (b s hs).1,past_first w hθ p D.hk D.ht u⟩
  · exact ⟨fun _ _ _ a b k => ExchangeReference.scale_interval hp a b k,
      (fun _ c d hv => ExchangeReference.no_tone p c d hv),
      (fun _ hk => ExchangeReference.contact_limit hp ha hk),
      fun _ hv => ExchangeReference.contact_absent hp ha hv⟩
  · rw [← bg]
    exact ExchangeBox.all_past h hl ha
  · rw [← bg]
    exact ExchangeBox.all_ends h hl ha
  · rw [← bg]
    exact ExchangeArm.all_ends h hl ha
  · rw [← bg]
    exact ExchangeBox.conserving D h hl ha
  · rw [← bg]
    exact ExchangeSqueezed.all_moving_ends h hl ha
  · rw [← bg]
    exact ExchangeArm.moving_direct h hp ha
  · rw [← bg]
    exact fun _ _ _ _ _ k hs hv _ path => ExchangeDirect.physicalD h hp ha hv k hs path
  · rw [← bg]
    exact fun _ _ _ _ _ k hs hv _ path =>
      ExchangeDirect.physicalD_order h hp ha hv (ExchangeAbel.prepared hp ha) k hs path
  · rw [← bg]
    intro R i j s hR c v hv
    exact ExchangeArm.limitC h hp ha hR c hv
      (fun a => ExchangeLate.two_whole hp ha (ExchangeAbel.prepared hp ha) a hR hR c.scale c.swap.scale)
  · rw [← bg]
    exact fun _ _ _ _ hR c _ hv => ExchangeGradient.physical h hp ha
      (ExchangeAbel.prepared hp ha) hR c hv
  · rw [← bg]
    exact fun _ _ _ _ hR c => ExchangeSqueezed.combined h hp ha hR c
  · rw [← bg]
    exact fun _ _ k x => ExchangeSingle.combined h hp ha D k x

theorem main (hg : g 0 = -1) (ha : p.α ≠ 0) (hl : 0<p.l) :
    Verified D p g pot ∧
    (∀ n : ℝ, 0<n → Verified D (Central.scale p n) g pot) ∧
    (p.m < p.l → ∀ K, Central.route D K → ∀ j, Central.Leading D p K j) := by
  have t (n : ℝ) (hn : 0<n) : Verified D (Central.scale p n) g pot := by
    apply verify D _ g pot hg
    · simpa only [Central.scale,dite_eq_left hn] using ha
    · simpa only [Central.scale,dite_eq_left hn] using mul_pos hn hl
  exact ⟨verify D p g pot hg ha hl,t,fun h K k j =>
    Central.asymptotic D p ha h K j (fun n hn => (t n hn).tree.finite K k j)⟩
end MWZ.Exchange

