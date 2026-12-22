module
public import MWZ.AttachSweep
/-! Diagram (b). The single-soft line is integrated first, then
the charged vertex, then the current vertex. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window MWZ.External MWZ.Spectrum
variable {p : Model} {K : Mom} {g : Action.Grad} {pot f u₀ : Wave} {P : Bool → Wave}
    {r t u v x y : ℝ} {c : Cutoffs}
    (h : EOM p g pot f u₀) (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2)
    (k : Shape K r t u)

def rawTermB (p : Model) (B₀ : ℂ) (K : Mom) (v : ℝ) (a : Bool) (x : ℝ) (b : Bool) (y : ℝ) :=
  norm p * three (fun z => Triad.read v (extract p
    (fun s => rawB p B₀ (Attach.route K s) true z ![b,a] ![y,x])
    (fun _ => HB p K true z ![b,a] ![y,x] * initial p a x)))

def integralB (p : Model) (B₀ : ℂ) (K : Mom) (v : ℝ) (c : Cutoffs) :=
  sweep c (fun a x => integrate c (rawTermB p B₀ K v a x))

lemma inputsB (p : Model) (r t u : ℝ) (v : ℝ) (_V : Vacuum r v) (c : Cutoffs) (a : Bool) :
    sourceB p r t u a = lightSource (c.window p.l v) (Dyson.leg t a) (Dyson.leg u a)
      (d p) (bg p) (Bulk.dot t u r) := by
  funext y
  simp only [lightSource,Cutoffs.window,sourceB,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

include h hp ha hv k
set_option maxHeartbeats 650000 in
lemma densityB (a b : Bool) (hx : x<0) (hy : y<0) :
    rawTermB p (f 0) K v a x b y =
    current p r a x * wave p v x *
      (MWZ.sign b * (I * sourceB p r t u b y) * link p (K 0+K 1) a b x y) := by
  have z (l : Option Bool) := (readB h hp ha hv (plus_mom k) l ![b,a] ![y,x] hx).limUnder_eq
  have e : prop p (K 0+K 1) ![b,a] ![y,x] 0 1 = link p (K 0+K 1) a b x y :=
    backwards _ _ _ _ _
  have eq : rawTermB p (f 0) K v a x b y = norm p *
      (three (fun l => Window.Split.direct p (K 0) (K 1) true l ![b] ![y]) *
      (ins p .current a x * Window.external (K 2) true a x) * link p (K 0+K 1) a b x y *
      wave p v x) := by
    dsimp only [rawTermB,three,Triad.read]
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero] at z
    rw [z none,z (some false),z (some true)]
    simp only [HB,e,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  rw [eq,charged k p ha b hy,current_weight p _ k.R k.pr a hx,norm]
  have hl := ofReal_ne_zero.mpr p.scale_pos.ne'
  have hn := ofReal_ne_zero.mpr ha
  field_simp

theorem integratedB (V : Vacuum r (-v)) (eq : V.u = BD.Schlafli.mode r (-v))
    (hc : c.a≤c.b) :
    integralB p (f 0) K (-v) c =
      Triad.factor p (-v) * (-I * Bulk.cubic (d p) p.l) *
        Triangle.bPlacement (d p) (bg p) V p.l t u c := by
  have ne : -v ≠ 0 := by
    have m : 0<p.m := Action.mu_pos p.principal
    simp only [neg_ne_zero];intro u;rw [u] at hv;nlinarith
  have n : (-v)^2=p.m^2 := by simpa using hv
  have reg (b : Bool) : Bulk.Reg (sourceB p r t u b) := by
    rw [inputsB p r t u (-v) V c]
    exact clight _ _ _ _ _ _
  have e (a : Bool) (x : ℝ) (hx : x<0) := collapse n hc k.S V eq reg a x
    (current p r a x * wave p (-v) x) (W := rawTermB p (f 0) K (-v) a x)
    (fun b _ hy => densityB h hp ha n k a b hx hy)
  have l : integralB p (f 0) K (-v) c =
      (Triad.factor p (-v) * (I * Bulk.cubic (d p) p.l)) *
      Triangle.outerValue c V (sourceB p r t u true) (sourceB p r t u false) := by
    apply sweep_eq V ne hc reg
    intro a x hx
    rw [e a x hx,current,wave]
    ring
  rw [l,inputsB p r t u (-v) V c true,inputsB p r t u (-v) V c false,
    Triangle.bPlacement,neg_mul,mul_neg,mul_neg,neg_mul,neg_neg]
  rfl
end MWZ.Attach
