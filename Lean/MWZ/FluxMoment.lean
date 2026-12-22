module
public import MWZ.FluxShift
/-! Derive the sum of the two mixing moments with the actual model couplings. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Flux
open InIn SoftRetarded MWZ.Window MWZ.Window.Split
variable (p : Model) (k : ℝ) (q b : Bool)
def chem := -Split.freq p q
def scale := if q then -(p.α:ℂ)/p.Λ else (p.α:ℂ)/p.Λ
def legSign := Dyson.branchSign b
lemma leg_eq : legSign b ^ 2 = 1 := Dyson.branch_sq b
lemma simple :
    Split.source p k q false b =
      scale p q • bareSource (chem p q) k (legSign b) (leg_eq b) := by
  ext t : 1
  cases q <;> simp [Split.source,chem,scale,srcCoef,Window.charge,bareSource,SoftRetarded.source,
    Dyson.leg,legSign] <;> ring

lemma derivative :
    Split.source p k q true b =
      (scale p q * ((p.c:ℂ) - 1)) • shifted k (chem p q) p.m (legSign b) (leg_eq b) := by
  ext t : 1
  cases q <;> simp [Split.source,chem,scale,srcCoef,Window.charge,shifted,shiftWindow,
    Cutoffs.window,Dyson.leg,legSign,Model.BG,χ,Split.freq,ix,map_ofNat] <;>
    ring_nf <;> simp only [I_sq] <;> ring

lemma bound_eq (u du : Wave) (t : ℝ) :
    bracket (field p q false k) u du t =
      scale p q * bracket (vacuumPart (k := k) (m := p.m) (chem p q)) u du t ∧
    bracket (field p q true k) u du t = 0 := by
  have h : base p q false = scale p q * I := by
    cases q <;> simp [base,scale,srcCoef,Window.charge] <;> ring
  simp only [bracket,field,vacuumPart,particular,SoftRetarded.localTerm,chem,neg_neg,SoftRetarded.weight,h,
    show base p q true = 0 by rfl]
  constructor <;> ring

def coeffAt (y : Bool) (u du : Wave) (a : ℝ) :=
  SoftRetarded.coeff (field p q y k) a 0 u du (Split.source p k q y b)

variable {k} {u du : Wave} {a r : ℝ}
lemma coeff_sum (hu : Free k (Δ p.m) u du) (ha : a < 0) :
    coeffAt p k q b true u du a + coeffAt p k q b false u du a =
      scale p q * (p.c * bare k (chem p q) p.m (legSign b) (leg_eq b) u du a +
        (p.c - (1:ℂ)) * bracket (solution k (chem p q) p.m (legSign b) (leg_eq b)) u du a) := by
  have hm : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  have left (y : Bool) := coeff_limit (field p q y k) hm hu (regular p _ q y b)
    (quad_source p q y k b) ha
  have right := ((bare_late (chem p q) (legSign b) (leg_eq b) hu hm ha).const_mul (scale p q)).add
    ((shifted_late (chem p q) (legSign b) (leg_eq b) hu hm ha).const_mul (scale p q * ((p.c:ℂ) - 1)))
  have e := (left true).add (left false)
  apply tendsto_nhds_unique e
  rw [show scale p q * (↑p.c * bare k (chem p q) p.m (legSign b) (leg_eq b) u du a +
      (↑p.c - (1:ℂ)) * bracket (solution k (chem p q) p.m (legSign b) (leg_eq b)) u du a) =
      scale p q * bare k (chem p q) p.m (legSign b) (leg_eq b) u du a +
      scale p q * ((p.c:ℂ)-1) * (bare k (chem p q) p.m (legSign b) (leg_eq b) u du a +
        bracket (solution k (chem p q) p.m (legSign b) (leg_eq b)) u du a) by ring]
  apply right.congr'
  exact .of_forall fun x => by
    have e (z : ℂ) (V : Wave) : density u (z • V) = fun t => z * density u V t := by
      ext t : 1
      simp only [density,Pi.smul_apply,smul_eq_mul]
      ring
    simp only [simple,derivative,e,intervalIntegral.integral_const_mul,
      (bound_eq p k q u du x).1,(bound_eq p k q u du x).2]
    ring

lemma coeff_total (hu : Free k (Δ p.m) u du) (hv : Incoming k r u du)
    (hr : (r:ℂ)=legSign b) :
    Tendsto (fun a => coeffAt p k q b true u du a + coeffAt p k q b false u du a)
      atBot (𝓝 (scale p q * p.c * whole k (chem p q) p.m (legSign b) (leg_eq b) u du)) := by
  have hm : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  have h := (((bare_past (chem p q) _ (leg_eq b) hr hu hm hv).const_mul (p.c:ℂ)).add
    ((past_shift (m := p.m) (chem p q) _ (leg_eq b) hr hv).const_mul (p.c - (1:ℂ)))).const_mul (scale p q)
  rw [mul_zero,add_zero,← mul_assoc] at h
  apply h.congr'
  filter_upwards [eventually_lt_atBot 0] with a ha
  exact (coeff_sum p q b hu ha).symm
end MWZ.Flux
