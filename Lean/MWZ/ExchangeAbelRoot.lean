module
public import MWZ.ExchangeAbelForcing
/-! Sources for the exact soft-line error after rescaling to a moving
soft momentum. In particular the q² times the leading powers belongs
to the source, not to an input boundary condition. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeAbel
open MWZ.Spectrum MWZ.Window MWZ.External

def harmonic (p : Model) (v q t : ℝ) :=
  tone v q * (Triad.factor p v * Bulk.power (Δ v) t)

def errorSource (p : Model) (a : Bool) (q t : ℝ) :=
  (External.both p 1 a - SoftRetarded.forcing 1 (-p.l) p.m I (extNorm 1)) (q*t) /
    (q:ℂ)^(3/2:ℂ) -
  ((q:ℂ)*t)^2 * (harmonic p p.m q t + harmonic p (-p.m) q t)

lemma tiny (v : ℝ) : Tendsto (fun q : ℝ => (q:ℂ)^2 * tone v q) pos0 (𝓝 0) := by
  have i : Tendsto (fun q : ℝ => q^2) pos0 (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0))).pow 2)
  apply squeeze_zero_norm' _ i
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [norm_mul,tone,amp_unit _ hq,norm_pow,norm_real,Real.norm_of_nonneg (mem_Ioi.mp hq).le,mul_one]

theorem harmonic_forcing (p : Model) (v : ℝ) :
    Forcing (ix p.l) (fun q t => ((q:ℂ)*t)^2 * harmonic p v q t) := by
  let z := ix p.l + Δ v
  have hz : z.re<3 := by norm_num [z,ix,Δ]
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
  rw [harmonic,show Bulk.power z t = Bulk.power (ix p.l) t * Bulk.power (Δ v) t by
    exact cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne')]
  unfold F
  ring

def root (p : Model) (a : Bool) (q t : ℝ) :=
  (External.both p 1 a - SoftRetarded.forcing 1 (-p.l) p.m I (extNorm 1)) (q*t) /
    (q:ℂ)^(3/2:ℂ)

theorem root_forcing (p : Model) (a : Bool) : Forcing (ix p.l) (root p a) := by
  let σ := Dyson.branchSign a
  let B := -2*(1-(p.c:ℂ))*p.l*χ 1 p.l p.m
  let G := SoftRetarded.weight (-p.l) p.m I (extNorm 1)
  have h := (light_bound σ (Dyson.branch_sq a)).scale (I*extNorm 1)
  have d := (square_bound σ (by cases a <;> simp [σ,Dyson.branchSign])).scale (-B*extNorm 1)
  have f := (square_bound 0 rfl).scale (-G)
  let L := fun q : ℝ => (q:ℂ)^ix (-p.l)
  let U := fun (q t : ℝ) =>
    I*extNorm 1 * lightSource σ q t + -B*extNorm 1 * squareSource σ q t +
      -G * squareSource 0 q t
  have m : Forcing 0 U := (h.plus d).plus f
  have g : Forcing 0 (fun q t => L q * U q t) := by
    have eq (n : ℕ) (q : ℝ) (w : ℂ) :
        entry n 0 w (fun t => L q * U q t) = fun t => L q * entry n 0 w (U q) t := by
      funext t
      unfold entry
      ring
    have j (n : ℕ) (q : ℝ) (w : ℂ) :
        moment n 0 w (fun t => L q * U q t) = L q * moment n 0 w (U q) := by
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
  have h₁ : Bulk.power (ix p.l) t * Bulk.power (ix (-p.l)) t = 1 := by
    rw [Bulk.power,Bulk.power,← cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne')]
    simp [ix]
  simp only [root,Pi.sub_apply,External.both,SoftRetarded.total,SoftRetarded.forcing,
    SoftRetarded.source,vel,Bulk.external,Bulk.light,plane,SoftRetarded.power_scaled hq ht,ofReal_mul,
    U,L,lightSource,squareSource,B,G,σ,ofReal_one,one_mul,mul_one,mul_zero,zero_mul,exp_zero]
  rw [show Bulk.power 0 t = 1 by simp [Bulk.power],one_mul]
  have ok : Bulk.power (ix p.l) t ≠ 0 := left_ne_zero_of_mul_eq_one h₁
  rw [show Bulk.power (ix (-p.l)) t = (Bulk.power (ix p.l) t)⁻¹ from
    (eq_inv_of_mul_eq_one_right h₁)]
  simp only [div_eq_mul_inv]
  field_simp [ok]
  ring
end MWZ.ExchangeAbel
