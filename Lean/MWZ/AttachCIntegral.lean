module
public import MWZ.AttachC
/-! Integrate the two Wick paths in their own hard routing. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window MWZ.External
variable {p : Model} {K : Mom} {g : Action.Grad} {pot f u₀ : Wave} {P : Bool → Wave}
    {r t u v x y : ℝ} {c : Cutoffs}
    (h : EOM p g pot f u₀) (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2)
    (k : Shape K t u r)

lemma agree {A B : Bool → Wave} (h : ∀ b y, y ∈ Icc c.a c.b → A b y = B b y) :
    integrate c A = integrate c B := by
  unfold integrate
  apply Finset.sum_congr rfl
  intro b _
  apply integral_congr_ae
  filter_upwards [(Dyson.conformal c).support] with y hy
  exact h b y hy

def sourceC (p : Model) (V : Vacuum r v) (c : Cutoffs) (k : ℝ) (a : Bool) :=
  vel (Dyson.leg k a).v * lineMix p V c a

include h hp ha hv k
lemma orderedC (V : Vacuum r v) (eq : V.u = BD.Schlafli.mode r v) (hc : c.a≤c.b)
    (s : Bool) (J : Vacuum (out t u s) v) (eq' : J.u = BD.Schlafli.mode (out t u s) v)
    (hf : ∀ b, Bulk.Reg (sourceC p V c (out u t s) b)) (a : Bool) (hx : x<0) :
    outerC p (f 0) K v s c a x = (Triad.factor p v*(I*Bulk.cubic (d p) p.l^2)) *
    MWZ.sign a * vel (Dyson.leg (out t u s) a).v x *
      Bulk.power (Δ v) x * kernel J c (sourceC p V c (out u t s)) a x := by
  let B := current p (out t u s) a x * wave p v x * Bulk.cubic (d p) p.l
  let G := sourceC p V c (out u t s)
  have e : mag (edge K s) = out t u s := by
    cases s
    · exact k.S
    · exact k.T
  have q : outerC p (f 0) K v s c a x =
      integrate c (fun b y => B * (MWZ.sign b * (I * G b y) * link p (edge K s) a b x y)) := by
    apply agree
    intro b y hy
    have z := mix_eq V ha hv k.U eq (W := rawTermC p (f 0) K v s a x b y)
      (fun j e _ hz => densityC h hp ha hv k s a b hx (hy.2.trans_lt c.hb) j e hz) hy
    rw [z]
    simp only [currents,B,G,current,sourceC,Pi.mul_apply]
    ring
  rw [q,collapse hv hc e J eq' hf a x B (fun _ _ _ => rfl)]
  simp only [B,current,wave]
  ring

theorem partialC (V : Vacuum r (-v)) (eq : V.u = BD.Schlafli.mode r (-v)) (hc : c.a≤c.b)
    (s : Bool) (J : Vacuum (out t u s) (-v)) (eq' : J.u = BD.Schlafli.mode (out t u s) (-v)) :
    sweep c (outerC p (f 0) K (-v) s c) = (Triad.factor p (-v)*(I*Bulk.cubic (d p) p.l^2)) *
      Triangle.outerValue c J (sourceC p V c (out u t s) true) (sourceC p V c (out u t s) false) := by
  have n : (-v)^2=p.m^2 := by simpa using hv
  have hf (b : Bool) : Bulk.Reg (sourceC p V c (out u t s) b) := by
    apply (cvel (Dyson.leg _ _).cv).mul
    have q := Triad.mix_reg (d p) (bg p) V p.l n (dict ha n) r r c
    cases b
    · exact q.2
    · exact q.1
  apply sweep_eq J (nz n) hc hf
  exact fun _ _ hx => orderedC h hp ha n k V eq hc s J eq' hf _ hx

theorem integratedC (V : Vacuum r (-v)) (eq : V.u = BD.Schlafli.mode r (-v)) (hc : c.a≤c.b)
    (E : Vacuum t (-v)) (eq' : E.u = BD.Schlafli.mode t (-v))
    (F : Vacuum u (-v)) (eq'' : F.u = BD.Schlafli.mode u (-v)) :
    integralC p (f 0) K (-v) c =
      Triad.factor p (-v) * (-I * Bulk.cubic (d p) p.l^2) *
        Triangle.fullC (d p) (bg p) V E F p.l c := by
  rw [integralC,partialC h hp ha hv k V eq hc false E eq',
    partialC h hp ha hv k V eq hc true F eq'',Triangle.fullC]
  simp only [sourceC,out,lineMix,ite_true,Bool.false_eq_true,ite_false,Dyson.leg,Dyson.branchSign,
    SK.plus,SK.minus,Sample.W,Sample.V,Sample.U,Sample.G,Bulk.external,Triangle.incoming,Triangle.returning]
  ring
end MWZ.Attach
