module
public import MWZ.ExchangeAbelMellin
/-! Fourier moments of the actual soft remainder for every imaginary
Mellin weight. The unit signs and harmonic ansatz are fixed by the
same physical soft convolution as in the unshifted theorem. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeAbel
open MWZ.Spectrum MWZ.Window MWZ.External
namespace Mellin
variable (d₀ : ℂ) (hd : d₀.re=0)
include hd
theorem harmonic_forcing (p : Model) (v : ℝ) :
    Forcing d₀ (fun q t => ((q:ℂ)*t)^2 * harmonic p v q t) := by
  let z := d₀ + Δ v
  have hz : z.re<3 := by norm_num [z,hd,ix,Δ]
  let F := fun q : ℝ => fun t : ℝ => ((q:ℂ)^2*tone v q)*(t:ℂ)^2
  have a : Forcing z F := by
    have m (n : ℕ) (q : ℝ) (w : ℂ) :
        entry n z w (F q) = fun t => ((q:ℂ)^2*tone v q)*entry (n+2) z w (fun _ => 1) t := by
      funext t
      simp only [entry,pw,F,pow_add]
      ring
    have j (n : ℕ) (q : ℝ) (w : ℂ) :
        moment n z w (F q) = ((q:ℂ)^2*tone v q)*moment (n+2) z w (fun _ => 1) := by
      rw [moment,m,integral_const_mul];rfl
    constructor
    · intro n q w _ hw
      rw [m]
      exact (low_const.integrable _ _ hw).const_mul _
    · simp only [j]
      simpa only [zero_mul] using (tiny v).mul_const (moment (0+2) z 1 (fun _ => 1))
    intro n K w hK d hw
    simp only [j]
    simpa only [zero_mul] using (frozen (tiny v)).mul (plain_reads (n+2) z hz hK d hw)
  apply (a.scale (Triad.factor p v)).rephase
  intro q _ t ht
  rw [harmonic,show Bulk.power z t = Bulk.power d₀ t * Bulk.power (Δ v) t by
    exact cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne')]
  unfold F
  ring

theorem root_forcing (p : Model) (a : Bool) : Forcing d₀ (root p a) := by
  let σ := Dyson.branchSign a
  let B := -2*(1-(p.c:ℂ))*p.l*χ 1 p.l p.m
  let G := SoftRetarded.weight (-p.l) p.m I (extNorm 1)
  let Z := d₀ + ix (-p.l)
  have hZ : Z.re = 0 := by simp [Z,ix,hd]
  have h := (light_bound Z hZ σ (Dyson.branch_sq a)).scale (I*extNorm 1)
  have d := (square_bound Z hZ σ (by cases a <;> simp [σ,Dyson.branchSign])).scale (-B*extNorm 1)
  have f := (square_bound Z hZ 0 rfl).scale (-G)
  let L := fun q : ℝ => (q:ℂ)^ix (-p.l)
  let U := fun (q t : ℝ) =>
    I*extNorm 1 * lightSource σ q t + -B*extNorm 1 * squareSource σ q t +
      -G * squareSource 0 q t
  have m : Forcing Z U := (h.plus d).plus f
  have g : Forcing Z (fun q t => L q * U q t) := by
    have eq (n : ℕ) (q : ℝ) (w : ℂ) :
        entry n Z w (fun t => L q * U q t) = fun t => L q * entry n Z w (U q) t := by
      funext t
      unfold entry
      ring
    have j (n : ℕ) (q : ℝ) (w : ℂ) :
        moment n Z w (fun t => L q * U q t) = L q * moment n Z w (U q) := by
      rw [moment,eq,integral_const_mul]; rfl
    constructor
    · intro n q w hq hw
      rw [eq]
      exact (m.int n q w hq hw).const_mul _
    · simp only [j]
      exact vanishes (-p.l) m.one
    intro n K v hK k hv
    obtain ⟨A,b,c⟩ := m.waves n K v hK k hv
    simp only [j]
    exact ⟨fun q => L q * A q,b.mono fun q t => t.const_mul (L q),vanishes (-p.l) c⟩
  apply g.rephase
  intro q hq t ht
  rw [show Bulk.power Z t = Bulk.power d₀ t * Bulk.power (ix (-p.l)) t by
    exact cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne')]
  simp only [root,Pi.sub_apply,External.both,SoftRetarded.total,SoftRetarded.forcing,
    SoftRetarded.source,vel,Bulk.external,Bulk.light,plane,SoftRetarded.power_scaled hq ht,ofReal_mul,
    U,L,lightSource,squareSource,B,G,σ,ofReal_one,one_mul,mul_one,mul_zero,zero_mul,exp_zero]
  simp only [div_eq_mul_inv]
  ring_nf

lemma actual_force (p : Model) (a : Bool) : Forcing d₀ (errorSource p a) := by
  have h := ((root_forcing d₀ hd p a).plus
    (((harmonic_forcing d₀ hd p p.m).plus (harmonic_forcing d₀ hd p (-p.m))).scale (-1)))
  apply h.rephase
  intro q _ x _
  rw [errorSource,root]
  ring
end Mellin

def General (p : Model) (P : Bool → Wave) (z : ℂ) : Prop :=
  ∀ (n : ℕ) (a : Bool) (K : Wave) (v : ℂ), (∀ q, (K q).re=0) → Tendsto K pos0 (𝓝 v) → v≠0 →
    Reads (fun q e => moment n z (freq K q e) (SoftRetarded.softError p.l p.m p.c (P a) q)) 0

variable {p : Model} {P : Bool → Wave} {q : ℝ}
theorem generalized (hp : Physical p P) (ha : p.α ≠ 0) (z : ℂ) (hz : z.re=0) : General p P z := by
  intro n a K v hK d hv
  choose! V g using fun q hq => physical_DE hp ha a (q := q) hq
  obtain ⟨_,e⟩ := soft_growth hp a
  exact hierarchy g e (Mellin.actual_force z hz p a) hK d hz hv n

lemma soft_integrable (hp : External.Physical p P) (a : Bool) (hq : 0<q) (n : ℕ)
    {w : ℂ} (hw : 0<w.re) (z : ℂ) :
    IntegrableOn (entry n z w (SoftRetarded.softError p.l p.m p.c (P a) q)) (Iic (-1)) := by
  obtain ⟨_,d⟩ := soft_growth hp a
  exact (d.growth q hq).integrable _ _ hw
end MWZ.ExchangeAbel

