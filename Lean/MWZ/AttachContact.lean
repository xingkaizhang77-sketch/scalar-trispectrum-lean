module
public import MWZ.AttachRead
/-! Integrated direct graph from the Wick density in units of k123. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad
variable {p : Model} {K : Mom} {g : Action.Grad} {pot f u : Wave} {P : Bool → Wave} {v : ℝ}
    (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2)

def along (r t u : ℝ) : Mom := fun i => if i=0 then ray r else if i=1 then ray t else ray u

def directTerm (p : Model) (B₀ : ℂ) (K : Mom) (v : ℝ) (b : Bool) (t : ℝ) :=
  read v (extract p (fun k => rawD p B₀ (Attach.route K k) true ![b] ![t])
    (fun _ => HD p K true ![b] ![t] * initial p b t))

def integralD (p : Model) (B₀ : ℂ) (v r t u : ℝ) (c : Cutoffs) :=
  Triangle.norm r t u *
    (∫ x in c.a..c.b, (-1/(x:ℂ))^4 * ((p.Λ:ℂ)^3/p.α) *
      (directTerm p B₀ (along r t u) v false x + directTerm p B₀ (along r t u) v true x))

lemma light (x : Vec) (hx : 0<mag x) (b : Bool) (t : ℝ) :
    Window.external x false b t = (Dyson.leg (mag x) b).f t :=
  Dyson.external_eq (fun _ => mag x) (i := 0) hx b t

lemma slope (x : Vec) (hx : 0<mag x) (b : Bool) {t : ℝ} (ht : t<0) :
    Window.external x true b t = (Dyson.leg (mag x) b).v t :=
  Dyson.slope_eq (fun _ => mag x) (i := 0) hx b ht

include h hp ha hv
lemma densityD {r t u : ℝ} (hr : 0<r) (ht : 0<t) (hu : 0<u) (b : Bool) {x : ℝ} (hx : x<0) :
    ((p.Λ:ℂ)^3/p.α) * directTerm p (f 0) (along r t u) v b x =
    -(MWZ.sign b)*Bulk.power (ix p.l) x * ((Dyson.leg r b).f x * (Dyson.leg t b).f x *
      (Dyson.leg u b).f x) * wave p v x := by
  have z := (readD h hp ha hv (along r t u) ![b] ![x] hx).limUnder_eq
  unfold directTerm Triad.read
  erw [z]
  have l (k : ℝ) (hk : 0<k) : Window.external (ray k) false b x = (Dyson.leg k b).f x := by
    rw [light _ (by rwa [radial hk]),radial hk]
  have n := ofReal_ne_zero.mpr ha
  have a := ofReal_ne_zero.mpr p.scale_pos.ne'
  simp [HD,ins,Window.factor,Window.charge,along,l r hr,l t ht,l u hu,Link.phase_eq _ _ hx]
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem integrated {r t u : ℝ} (hr : 0<r) (ht : 0<t) (hu : 0<u)
    (D : Vacuum r v) {c : Cutoffs} (_hc : c.a ≤ c.b) :
    integralD p (f 0) v r t u c = Triad.factor p v * SK.extract p.l t u D.kernel c Sample.Q := by
  let X := SK.plus p.l t u D.kernel c
  let Y := SK.minus p.l t u D.kernel c
  have reg (A : Sample (Δ v) (ix p.l) t u r) :
      IntervalIntegrable (fun x => (-1/(x:ℂ))^4 * A.w.P x * A.w.S x *
        (A.U.f*A.V.f*A.W.f) x) volume c.a c.b :=
    (((((Triad.metric 4).mul A.w.cp).mul A.w.cs).mul ((A.U.cf.mul A.V.cf).mul A.W.cf)).mono
      (InIn.negInterval c.ha c.hb)).intervalIntegrable
  have g := intervalIntegral.integral_sub (reg Y) (reg X)
  rw [integralD,SK.extract]
  change _ = Triad.factor p v * (Triangle.norm r t u * (Y.Q-X.Q))
  rw [mul_left_comm,← show _ = Y.Q - X.Q from g]
  apply congrArg (fun x : ℂ => Triangle.norm r t u * x)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  have l : x<0 := InIn.negInterval c.ha c.hb hx
  dsimp only
  rw [mul_assoc _ ((p.Λ:ℂ)^3/p.α),mul_add,densityD h hp ha hv hr ht hu false l,
    densityD h hp ha hv hr ht hu true l]
  simp only [X,Y,SK.plus,SK.minus,Cutoffs.window,Sample.U,Sample.V,Sample.W,
    Dyson.leg,MWZ.sign,Dyson.branchSign,Bulk.external,Pi.mul_apply,wave,
    Bool.false_eq_true,ite_false,ite_true]
  ring
end MWZ.Attach
