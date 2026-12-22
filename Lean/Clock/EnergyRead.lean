module
public import Clock.HardTailResponse
public import Clock.HardEnergySource
public import Clock.Regular
public import Clock.BDModeVacuum

/-! Read the energy equation on real-time SK samples. The two surfaces
are combined *before* removing the regulator, with their exact polynomial
coefficients. The inhomogeneity is an evaluated contact integral. -/
open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn Energy

variable {r m : ℝ} (l p q : ℝ) (L : Kernel r (Δ m))

def surface (x : ℝ) (c : Cutoffs) := extract l p q L c (fun A =>
  2*(A.atSum x).edge + (↑(x-q:ℝ):ℂ)*(q:ℂ)*(A.atSum x).edge₂)

def measured (j : ℕ) (x : ℝ) (c : Cutoffs) :=
  extract l p q L c (fun A => (A.atSum x).moment j)

lemma regular_measured (j : ℕ) (x : ℝ) : Regular (measured l p q L j x) :=
  regular_atSum l p q L x (fun A => A.moment j) 0 0 1 j (by simp)

lemma regular_surface (x : ℝ) : Regular (surface l p q L x) :=
  regular_atSum l p q L x (fun A => 2*A.edge+(↑(x-q:ℝ):ℂ)*(q:ℂ)*A.edge₂) 2 ((↑(x-q:ℝ):ℂ)*(q:ℂ)) 0 0 (by simp)

lemma sample_energy_ode (x : ℝ) (A : Sample (Δ m) (ix l) p q r) :
    (P r x*(-I))*(A.atSum x).moment 3 +
      (2*(x:ℂ)^2*Δ m-((x:ℂ)^2-r^2))*(A.atSum x).moment 2 =
    -I*((A.atSum x).Q+(↑(x-q:ℝ):ℂ)*(q:ℂ)*(A.atSum x).forcing 2) +
      (2*(A.atSum x).edge+(↑(x-q:ℝ):ℂ)*(q:ℂ)*(A.atSum x).edge₂) := by
  have h := A.energy_ode x
  rw [(A.deriv_atSum 2 x).deriv] at h
  unfold Sample.rhsODE at h
  unfold P
  push_cast at h ⊢
  linear_combination h

/-- Pass the finite identity through the two limits. -/
lemma transport (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) {x : ℝ} (hx : r ≤ x)
    {X Z : ℂ} (hX : Evaluates (observation (measured l p q L 2 x)) X)
    (hZ : Evaluates (observation (measured l p q L 3 x)) Z)
    (he : Evaluates (observation (surface l p q L x)) 0) :
    (P r x*(-I))*Z + (2*(x:ℂ)^2*Δ m-((x:ℂ)^2-r^2))*X =
    -I*pref (l+m) p q r*((x:ℂ)+r)^(-s (l+m))*(1/s (l+m)+Energy.A r x) := by
  let a := ((P r x:ℂ)*(-I))
  let b := 2*(x:ℂ)^2*Δ m-((x:ℂ)^2-r^2)
  have H : Reads _ X := ⟨regular_measured l p q L 2 x,hX⟩
  have J : Reads _ Z := ⟨regular_measured l p q L 3 x,hZ⟩
  have E : Reads _ 0 := ⟨regular_surface l p q L x,he⟩
  have K := read_energy_source l p q L x hp hq hr hx
  have left := (J.scale a).add (H.scale b)
  have right := (K.scale (-I)).add E
  rw [add_zero] at right
  unfold Energy.A pref
  simp only [ofReal_div,ofReal_mul,ofReal_pow,ofReal_add] at right ⊢
  rw [← mul_assoc,← mul_assoc] at right
  apply left.unique
  convert right using 1
  ext c : 1
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,measured,surface,extract,
    LinearMap.coe_mk,AddHom.coe_mk,a,b]
  linear_combination 8*((p:ℂ)*q*r)^2*(sample_energy_ode l p q x (minus l p q L c)) -
    8*((p:ℂ)*q*r)^2*(sample_energy_ode l p q x (plus l p q L c))

theorem read_leg {X Z : ℂ}
    (hX : Evaluates (observation (measured l p q L 2 (p+q))) X)
    (hZ : Evaluates (observation (measured l p q L 3 (p+q))) Z) :
    Reads (integral l p q L) (-2*I*responseY p q X Z) := by
  have H : Reads _ X := ⟨regular_measured l p q L 2 (p+q),hX⟩
  have J : Reads _ Z := ⟨regular_measured l p q L 3 (p+q),hZ⟩
  have eq := ((H.scale (-((p:ℂ)^2+q^2))).add (J.scale (-I*p*q*(p+q)))).scale (-2*I)
  unfold responseY
  convert eq using 1
  ext c : 1
  have ea (A : Sample (Δ m) (ix l) p q r) (j : ℕ) :
      (A.atSum (p+q)).moment j = A.moment j := by
    unfold Sample.moment
    congr 1
    ext t : 1
    simp only [Sample.mono,Sample.atSum,Sample.E,Sample.F,Sample.G,
      Sample.U,add_sub_cancel_right]
  simp only [integral_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,measured,extract,
    LinearMap.coe_mk,AddHom.coe_mk,ea, (Sample.polynomial _).1]
  ring
end Clock.Bulk.SK
