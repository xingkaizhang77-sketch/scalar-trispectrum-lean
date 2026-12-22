module
public import Clock.EnergyRead
public import Clock.UniformFutureTerm
public import Clock.MeasuredEquation
/-! The equal hard pair in the collapsed limit. At external energy r,
the combined surface in the energy equation is precisely a single
light-leg flux. This removes the endpoint from the charged cut. -/
open Complex Set Filter MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.PairFlux
open InIn

variable {r m l : ℝ}

/-- Direct vertex, one placement of the charged mixing, and its Green flux. -/
def direct (A : Sample (Δ m) (ix l) r r r) := A.w.avg (A.U.f*A.U.f)

def mixed (A : Sample (Δ m) (ix l) r r r) :=
  ∫ t in A.w.a..A.w.b, lhs A.w.S A.U.v A.G.f t

def boundary (A : Sample (Δ m) (ix l) r r r) :=
  A.w.edge (flux (Δ m) A.w.S A.U.f A.U.v A.G.f A.G.v)

/-- The branch order is that of `SK.extract`. -/
def pair (l : ℝ) (L : Kernel r (Δ m)) (f : Sample (Δ m) (ix l) r r r → ℂ)
    (c : Cutoffs) := f (minus l r r L c) - f (plus l r r L c)

lemma reduce (A : Sample (Δ m) (ix l) r r r) :
    mixed A + boundary A / (2*Δ m) = pinch (Δ m) (-I*direct A) := by
  have hz : Δ m ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  have e := cut_eq A.w A.U A.G hz
  have f : A.U.f*charge A.w A.U = (-I) • (A.w.P*(A.U.f*A.U.f)) := by
    ext t : 1
    simp only [charge,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
    ring
  rw [f,mass_scale,mass_phase] at e
  exact e

private lemma term (A : Sample (Δ m) (ix l) r r r) (h : A.i = extNorm r)
    (j : A.j = extNorm r) (k : A.k = extNorm r) (t : ℝ) (ht : t < 0) :
    upperTerm (A.atSum r) t =
      extNorm r * flux (Δ m) A.w.S A.U.f A.U.v A.G.f A.G.v t := by
  rw [term_eq A r t ht]
  simp only [flux,Sample.U,light,plane,h,j,k]
  ring

lemma surface_eq (l : ℝ) (L : Kernel r (Δ m)) (hr : 0 < r) :
    surface l r r L r = (4*(r:ℂ)^3) • pair l L boundary := by
  ext c : 1
  rw [split_surface]
  let A := plus l r r L c
  let B := minus l r r L c
  change 8*((r:ℂ)*r*r)^2 * (upperTerm (B.atSum r) c.b - upperTerm (A.atSum r) c.b) -
    8*((r:ℂ)*r*r)^2 * (upperTerm (B.atSum r) c.a - upperTerm (A.atSum r) c.a) =
    (4*(r:ℂ)^3)*(boundary B - boundary A)
  rw [term B rfl rfl rfl c.b c.hb,term A rfl rfl rfl c.b c.hb,
    term B rfl rfl rfl c.a c.ha,term A rfl rfl rfl c.a c.ha]
  unfold boundary Window.edge
  have h := ofReal_ne_zero.mpr hr.ne'
  simp only [show A.w.a = c.a from rfl, show A.w.b = c.b from rfl,
    show B.w.a = c.a from rfl, show B.w.b = c.b from rfl,extNorm]
  field_simp
  ring

theorem boundary_zero (l : ℝ) (V : Vacuum r m) (hb : Boundary l r r V.kernel) :
    Reads (pair l V.kernel boundary) 0 := by
  obtain ⟨f,u,v⟩ := hb
  have hr := V.pos
  have hx : r ∈ Icc r (r+r) := ⟨le_rfl,by linarith⟩
  have k : Reads (surface l r r V.kernel r) 0 :=
    ⟨regular_surface l r r V.kernel r,fun e => f e r,
      fun e he => (u e he).tendsto_at hx,v.tendsto_at hx⟩
  have z : 4*(r:ℂ)^3 ≠ 0 := by simp [hr.ne']
  rw [surface_eq _ _ hr] at k
  have w := k.scale ((4*(r:ℂ)^3)⁻¹)
  rw [smul_smul,inv_mul_cancel₀ z,one_smul,mul_zero] at w
  exact w

private lemma direct_eq (A : Sample (Δ m) (ix l) r r r) (h : A.i = extNorm r)
    (j : A.j = extNorm r) (k : A.k = extNorm r) :
    (A.atSum r).Q = extNorm r * direct A := by
  unfold Sample.Q direct Window.avg
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [rhs,Sample.atSum,Sample.U,Sample.V,Sample.W,light,plane,Pi.mul_apply,h,j,k,
    sub_self,ofReal_zero,mul_zero,zero_mul,add_zero,exp_zero]
  ring

lemma contact_eq (l : ℝ) (L : Kernel r (Δ m)) (hr : 0 < r) :
    energyContact l r r L r = (4*(r:ℂ)^3) • pair l L direct := by
  ext c : 1
  let A := plus l r r L c
  let B := minus l r r L c
  simp only [energyContact,extract,LinearMap.coe_mk,AddHom.coe_mk,sub_self,ofReal_zero,
    zero_mul,add_zero,Pi.smul_apply,smul_eq_mul]
  rw [direct_eq B rfl rfl rfl,direct_eq A rfl rfl rfl]
  change _ = _ * (direct B - direct A)
  have h := ofReal_ne_zero.mpr hr.ne'
  unfold extNorm
  field_simp
  ring

/-- Remove the two equal external normalizations (2r³)⁻¹. -/
def stripped (l : ℝ) (L : Kernel r (Δ m)) (f : Sample (Δ m) (ix l) r r r → ℂ) :=
  (4*(r:ℂ)^6) • pair l L f

/-- Mellin value of the difference of the direct contact integrals at
total energy 2r, with the sign fixed by the return-minus-forward order. -/
def contact (w r : ℝ) :=
  -2*Complex.sinh (angle w)*J w*(↑(r+r:ℝ):ℂ)^(-s w)

theorem read_direct (l : ℝ) (V : Vacuum r m) :
    Reads (stripped l V.kernel direct) (contact (l+m) r) := by
  have hr := V.pos
  have h := (read_energy_source l r r V.kernel r hr hr hr le_rfl).scale ((r:ℂ)^3)
  change Reads ((r:ℂ)^3 • energyContact l r r V.kernel r) _ at h
  rw [contact_eq _ _ hr,smul_smul,show (r:ℂ)^3*(4*(r:ℂ)^3)=4*(r:ℂ)^6 by ring] at h
  convert h using 1
  · rfl
  unfold contact J
  rw [show 1/2+ix (l+m)=s (l+m)+2 by unfold s;ring,
    show ix (l+m)-3/2=s (l+m) from rfl,
    show ix (l+m)+5/2=s (l+m)+4 by unfold s;ring]
  have hr' := ofReal_ne_zero.mpr hr.ne'
  have r₂ : (↑(r+r:ℝ):ℂ) = 2*r := by push_cast;ring
  rw [r₂]
  field_simp [s_ne]
  ring

/-- One placement, starting with the unmodified double time integral.
The SK boundary is removed only after taking the common regulated limit. -/
theorem read_mixed (l : ℝ) (V : Vacuum r m) (hb : Boundary l r r V.kernel) :
    Reads (stripped l V.kernel mixed) (pinch (Δ m) (-I*contact (l+m) r)) := by
  have h := ((read_direct l V).scale (I/(2*Δ m))).add
    ((boundary_zero l V hb).scale (-(4*(r:ℂ)^6)/(2*Δ m)))
  convert h using 1
  · ext c : 1
    let A := plus l r r V.kernel c
    let B := minus l r r V.kernel c
    have a := reduce A
    have b := reduce B
    unfold pinch at a b
    simp only [stripped,pair,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    dsimp only [A,B] at a b
    linear_combination (4*(r:ℂ)^6)*b - (4*(r:ℂ)^6)*a
  · unfold pinch
    ring

/-- Both possible mixing placements in the equal pair yield the
charged relative coefficient M multiplying the same Mellin answer. -/
theorem read_diagram (l : ℝ) (V : Vacuum r m) (hb : Boundary l r r V.kernel) (d : ℂ) :
    Reads (fun c => -Bulk.cubic d l *
      (stripped l V.kernel mixed c + stripped l V.kernel mixed c))
      (Clock.M d (ix l) (Δ m) * contact (l+m) r) := by
  have h := read_mixed l V hb
  convert (h.add h).scale (-Bulk.cubic d l) using 1
  unfold Clock.M ix Bulk.cubic pinch
  ring

end Clock.Bulk.SK.PairFlux
