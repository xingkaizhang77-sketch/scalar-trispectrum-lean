module
public import MWZ.BDOrderAPath
public import MWZ.GeneralMain

/-! The collapsed signal from actual tilted SK integrals. First remove the
time boundaries at fixed nonzero physical momentum, then take the soft
limit. The inclination can be kept fixed, allowed to vary within the
sector or taken to zero from the prescribed side. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA
open MWZ.Window MWZ.Spectrum
set_option maxHeartbeats 1000000

def boundaryValue (p : Model) (K : Mom) (s : ℝ) :=
  limUnder pos0 (fun θ => signal p K θ s)

variable (D : Central.Data) (p : Model) (X : ℝ → Mom)

structure Result : Prop where
  real : General.Result p D.k D.t X
  angle : ∀ᶠ s in pos0, ∀ θ, 0<θ → θ≤1 → Comparison p (X s) s θ
  limit : ∀ᶠ s in pos0,
    Tendsto (fun θ => signal p (X s) θ s) pos0 (𝓝 (General.read p (X s) s)) ∧
    boundaryValue p (X s) s = General.read p (X s) s
  arbitrary : ∀ θ : ℝ → ℝ, (∀ᶠ s in pos0, θ s ∈ Ioc (0:ℝ) 1) →
    (∀ᶠ s in pos0, signal p (X s) (θ s) s = General.read p (X s) s) ∧
    Tendsto (fun s => signal p (X s) (θ s) s - General.actual p (X s) s) pos0 (𝓝 0) ∧
    ∀ n, Tendsto (fun s => signal p (X s) (θ s) s - Central.A (General.setS D s) p n)
      pos0 (𝓝 0)
  finite : Tendsto (fun s => boundaryValue p (X s) s - General.actual p (X s) s)
    pos0 (𝓝 0)
  paper : ∀ n, Tendsto (fun s => boundaryValue p (X s) s - Central.A (General.setS D s) p n)
    pos0 (𝓝 0)
  ordered : GeneralOrder.Reference p X (Probe.Geometry.quad D.k D.t 0) ∧
    GeneralOrder.MovingReference p X (Probe.Geometry.quad D.k D.t 0)

theorem from_general {g : Action.Grad} {pot : Wave} (h : General.Verified D p g pot)
    (path : General.Path D.k D.t X) : Result D p X := by
  have a := h.paths.anyCollapsed X path
  have t := along D.hk D.ht path a
  have j : ∀ᶠ s in pos0,
      Tendsto (fun θ => signal p (X s) θ s) pos0 (𝓝 (General.read p (X s) s)) ∧
      boundaryValue p (X s) s = General.read p (X s) s := by
    filter_upwards [t] with s c
    have u : Tendsto (fun θ => signal p (X s) θ s) pos0 (𝓝 (General.read p (X s) s)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioc_mem_nhdsGT one_pos] with θ b using (c θ b.1 b.2).result.1.symm
    exact ⟨u,u.limUnder_eq⟩
  refine ⟨a,t,j,?_,a.varying.congr' ?_,fun n => (h.paths.A X path n).congr' ?_,
    h.orderedLimit X path,h.movingReference X path⟩
  · intro θ k
    have u : ∀ᶠ s in pos0, signal p (X s) (θ s) s = General.read p (X s) s := by
      filter_upwards [t,k] with s m l using (m _ l.1 l.2).result.1
    exact ⟨u,a.varying.congr' (u.mono fun _ q => by rw [← q]),
      fun n => (h.paths.A X path n).congr' (u.mono fun _ q => by rw [← q])⟩
  · filter_upwards [j] with s m using by rw [m.2]
  · filter_upwards [j] with s m using by rw [m.2]

def All (D : Central.Data) (p : Model) :=
  ∀ X, General.Path D.k D.t X → Result D p X

variable (g : Action.Grad) (pot : Wave)
include pot
theorem verify (hg : g 0 = -1) (ha : p.α≠0) (hl : 0<p.l) : All D p :=
  fun X path => from_general D p X (General.verify D p g pot hg ha hl) path

/-- Same finite-parameter and same jointly scaled observables as
General.main. No hypothesis comparing the two boundary prescriptions. -/
theorem main (hg : g 0 = -1) (ha : p.α≠0) (hl : 0<p.l) :
    All D p ∧
    (∀ n : ℝ, 0<n → All D (Central.scale p n)) ∧
    (p.m < p.l → ∀ K, Central.route D K → ∀ j, Central.Leading D p K j) := by
  obtain ⟨a,b,c⟩ := General.main D p g pot hg ha hl
  exact ⟨fun Y path => from_general D p Y a path,
    fun n hn Y path => from_general D _ Y (b n hn) path,c⟩

include D in
theorem hard_band (hg : g 0 = -1) (ha : p.α≠0) (hl : 0<p.l)
    (d B : ℝ) (hd : 0<d) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ s in pos0, ∀ K, General.admissible d B s K →
      ∀ θ, 0<θ → θ≤1 → Comparison p K s θ ∧ ‖signal p K θ s - General.actual p K s‖ < ε := by
  apply General.transfer_all hd
  intro k l Y hk hl' c
  obtain ⟨f,v,h,bg,_⟩ := (General.verify D p g pot hg ha hl).paths.built.tree.background
  obtain ⟨P,hp⟩ := External.produce p hl
  have r := General.result h bg hp ha hk hl' (ExchangeDiff.orderedEnds p hk hl' ha hl) c
  filter_upwards [along hk hl' c r,Metric.tendsto_nhds.mp r.varying ε he] with s h' u
  intro θ ht le
  have t := h' θ ht le
  exact ⟨t,by rw [t.result.1]; simpa only [dist_zero_right] using u⟩
end MWZ.BDOrderA
