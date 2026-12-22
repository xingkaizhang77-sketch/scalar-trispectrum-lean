module
public import MWZ.PastCarrier
/-! The exact light and massive legs evaluated at a negative time.
No early expansion has been substituted in the integrands. -/
open Complex Filter MeasureTheory Set Clock Clock.Bulk Clock.Bulk.SK.Initial
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Past
open MWZ.Window MWZ.Window.Split Clock.BD.Schlafli
variable (p : Model) (k l : Vec) (q y : Bool) (v : ℝ)

def omega (a : Bool) (r : ℝ) := if a then -ix r else ix r
def normK (r : ℝ) : ℂ := 1/(Real.sqrt (2*r^3):ℂ)^2

lemma omega_re (a : Bool) (r : ℝ) : (omega a r).re = 0 := by
  cases a <;> simp [omega,ix]

lemma leg (j : Vec) (a : Bool) (t : ℝ) :
    Window.external j y a (-t) =
      (if y then -(mag j:ℂ)^2*t else 1-omega a (mag j)*t) *
        normK (mag j)*exp (omega a (mag j)*t) := by
  cases a <;> cases y <;>
    simp [Window.external,Light.slope,Light.external,Light.du,Light.u,normK,omega,ix,
      ← Complex.exp_conj] <;> ring_nf

lemma mode_eq (r m : ℝ) (a : Bool) {t : ℝ} (ht : 0<t) :
    massive a r m t = -(t:ℂ) * exp (omega a r*t) * slowMode a r m t := by
  have n := ofReal_ne_zero.mpr ht.ne'
  cases a <;> simp only [massive,slowMode,core,SK.Initial.H,ofReal_neg,omega,ix,ite_true,
    Bool.false_eq_true,ite_false,map_mul,map_div₀,map_neg,conj_I,conj_ofReal,
    ← Complex.exp_conj,mul_assoc] <;>
    rw [← mul_assoc (exp _),← Complex.exp_add,show _ + _ = (0:ℂ) by ring,Complex.exp_zero] <;>
    field_simp

def expo (b : Bool) := if b then Δ v - 1 else ix (Split.freq p q) - if y then 1 else 2
def rate (a : Bool) (r : ℝ) := I*MWZ.sign a*normK r
def midC (a : Bool) (r : ℝ) :=
  rate a r * (-2*(1-(p.c:ℂ))*p.l/(p.Λ:ℂ)) * (r:ℂ)^2
def mixC (a : Bool) (r : ℝ) := rate a r * srcCoef p q y

def poly (b a : Bool) (r : ℝ) : Wave :=
  if b then fun _ => midC p a r
  else if y then fun _ => mixC p q y a r*(r:ℂ)^2
  else Tall.affine (mixC p q y a r*omega a r) (-mixC p q y a r)

lemma poly_ok (b a : Bool) (r : ℝ) : Tall.bounded (poly p q y b a r) := by
  unfold poly
  split
  · exact Tall.fixed _
  split
  · exact Tall.fixed _
  exact Tall.affine_bound _ _

lemma switch_factor {t : ℝ} (ht : 0<t) :
    factor p (-t) (.mixing q y) =
      srcCoef p q y * (t:ℂ)^ix (Split.freq p q) * (if y then (t:ℂ) else 1) := by
  have h := Split.mul_phase p q (if y then
    -2*(1-(p.c:ℂ))*p.l*conj p.BG/(p.Λ:ℂ) else -I*p.α/(p.Λ:ℂ)) (neg_lt_zero.mpr ht)
  cases y
  · simpa [Window.factor,srcCoef,Bulk.power] using h
  · simpa [Window.factor,srcCoef,Bulk.power] using congrArg (· * (t:ℂ)) h
end MWZ.Past
