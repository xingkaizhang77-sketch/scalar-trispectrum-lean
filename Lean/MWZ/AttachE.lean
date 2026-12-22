module
public import MWZ.AttachShift
/-! Class (e), summing time and space gradients before the hard mixing. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window MWZ.External
variable {p : Model} {K : Mom} {g : Action.Grad} {pot f u₀ : Wave} {P : Bool → Wave}
    {r t u v x y : ℝ} {c : Cutoffs}
    (h : EOM p g pot f u₀) (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2)
    (k : Shape K r t u)

def rawTermE (p : Model) (B₀ : ℂ) (K : Mom) (v : ℝ)
    (a : Bool) (x : ℝ) (j b : Bool) (y : ℝ) :=
  norm p * ∑ s : Bool, Triad.read v (extract p
    (fun k => rawE p B₀ (Attach.route K k) true s j ![a,b] ![x,y])
    (fun _ => HE p K true s j ![a,b] ![x,y] * initial p a x))

def integralE (p : Model) (B₀ : ℂ) (K : Mom) (v r t u : ℝ) (c : Cutoffs) :=
  Triangle.norm r t u * ∑ a : Bool, ∫ x in c.a..c.b,
    (-1/(x:ℂ))^4 * adjusted p c (rawTermE p B₀ K v a x)

def pairE (p : Model) (v r t u : ℝ) (a : Bool) (x : ℝ) :=
  I * MWZ.sign a * Bulk.quartic (d p) *
  Bulk.cross (Dyson.leg t a) (Dyson.leg u a) (Bulk.dot t u r) x * wave p v x

include h hp ha hv k
set_option maxHeartbeats 650000 in
lemma densityE (a j b : Bool) (hx : x<0) (y : ℝ) :
    rawTermE p (f 0) K v a x j b y =
      pairE p v r t u a x * (weight p (K 2) j b y * link p (K 2) a b x y) := by
  have z (s : Bool) := (readE h hp ha hv (single_mom k) s j ![a,b] ![x,y] hx).limUnder_eq
  simp only [Matrix.cons_val_zero] at z
  have hi : 0<mag (K 0) := by rw [k.T];exact k.pt
  have hj : 0<mag (K 1) := by rw [k.U];exact k.pu
  have n := ofReal_ne_zero.mpr ha
  have m := ofReal_ne_zero.mpr p.scale_pos.ne'
  simp only [rawTermE,Fintype.sum_bool,Triad.read]
  rw [z true,z false]
  have ne (s : Bool) : ins p (.neutral s (K 0) (K 1)) a x = I * MWZ.sign a *
      ((1-(p.c:ℂ))/(p.Λ:ℂ)^2 * fac s (K 0) (K 1) x) := rfl
  simp [norm,HE,pairE,weight,link,pref,ne,fac,Bulk.cross,
    InIn.contraction,light _ hi,light _ hj,slope _ hi a hx,slope _ hj a hx,
    dot_eq,k.T,k.U,k.S,d,Bulk.quartic]
  field_simp
  ring

lemma endE (V : Vacuum r v) (eq : V.u = BD.Schlafli.mode r v) (a : Bool)
    (hx : x ∈ Icc c.a c.b) :
    adjusted p c (rawTermE p (f 0) K v a x) =
      pairE p v r t u a x * lineMix p V c a x := by
  exact mix_eq V ha hv k.R eq (fun j b y _ =>
    densityE h hp ha hv k a j b (hx.2.trans_lt c.hb) y) hx

theorem integratedE (V : Vacuum r (-v)) (eq : V.u = BD.Schlafli.mode r (-v)) (hc : c.a≤c.b) :
    integralE p (f 0) K (-v) r t u c =
      Triad.factor p (-v) * (-I * Bulk.quartic (d p)) *
        Triangle.fullE (d p) (bg p) V p.l t u c := by
  have n : (-v)^2=p.m^2 := by simpa using hv
  rw [integralE,Fintype.sum_bool,add_comm,Triangle.fullE]
  rw [mul_left_comm (Triad.factor p (-v) * _),mul_sub,sub_eq_add_neg]
  apply congrArg (fun z : ℂ => Triangle.norm r t u * z)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_neg]
  congr 1 <;> apply intervalIntegral.integral_congr <;> intro x hx <;> rw [uIcc_of_le hc] at hx
  all_goals
    simp only [endE h hp ha n k V eq _ hx,pairE,lineMix,wave,MWZ.sign,SK.plus,SK.minus,
      Triangle.incoming,Triangle.returning,Sample.G,Sample.V,Sample.W,Sample.U,Cutoffs.window,
      Dyson.leg,Dyson.branchSign,Bulk.external,rhs,ite_true,Bool.false_eq_true,ite_false]
    ring
end MWZ.Attach
