module
public import MWZ.ExchangeSurfaceEWick

/-! Add back the common-cutoff homogeneous correction and identify
the same SK value for the original Appendix-B placement. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSurface
open MWZ.Window MWZ.External MWZ.ExchangeBox MWZ.Attach MWZ.Spectrum MWZ.ExchangeAbel
open Clock.Bulk.SK
variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u₀ : Wave}
  {K : Mom} {r t u v : ℝ} {X : ℝ → Mom}
  (h : EOM p g pot f u₀) (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2)
  (sh : Shape K r t u) (m : PhysicalPath X K) (V : Vacuum r v)
  (eq : V.u = BD.Schlafli.mode r v)

include ha hv in
lemma line_reg (a : Bool) (w : Cutoffs) : Bulk.Reg (lineMix p V w a) := by
  have j := dict ha hv
  have k := nz hv
  cases a
  · let S := SK.minus p.l r r V.kernel w
    exact (shiftSol S.w S.U S.G (d p) p.l (bg p) rfl j).cont.congr
      (Triangle.returning_eq p.l r r V (d p) (bg p) k j w)
  · let S := SK.plus p.l r r V.kernel w
    exact (shiftSol S.w S.U S.G (d p) p.l (bg p) rfl j).cont.congr
      (Triangle.incoming_eq p.l r r V (d p) (bg p) k j w)

def exterior (p : Model) (B : ℂ) (X : ℝ → Mom) (r t u q e : ℝ) :=
  Triangle.norm r t u *
    (Attach.norm p * readE p B X true q e + Attach.norm p * readE p B X false q e)

def OrderedE (p : Model) (B : ℂ) (K : Mom) (X : ℝ → Mom) (v r t u : ℝ) :=
  EndsE p B X true ∧ EndsE p B X false ∧
    ∃ A, Terminal (exterior p B X r t u) v A ∧ SK.Reads (integralE p B K v r t u) A

def valueE (p : Model) (B : ℂ) (K : Mom) (v : ℝ) (a : Bool) (c : Cutoffs) :=
  ∫ x in c.a..c.b, (-1/(x:ℂ))^4 * adjusted p c (rawTermE p B K v a x)

variable (j : ∀ a : Bool, SK.Reads (fun c => ∫ x in c.a..c.b,
    (-1/(x:ℂ))^4 * pairE p v r t u a x * (lineMix p V c a x -
      conj (SoftRetarded.rescale r p.l (P (!a)) x))) 0)

include h hp ha hv sh m eq j
lemma branch_E (a : Bool) :
    EndsE p (f 0) X a ∧ ∃ A, Terminal (fun q e => Attach.norm p * readE p (f 0) X a q e) v A ∧
      SK.Reads (valueE p (f 0) K v a) A := by
  obtain ⟨A,f₁,f₂,f₃⟩ := physical_readE h hp ha sh m a hv
  refine ⟨f₁,_,f₂.scale _,?_⟩
  have z := f₃.add (j a)
  rw [add_zero] at z
  apply reads_window z
  intro c hc
  have n : Bulk.Reg (fun x => (-1/(x:ℂ))^4 * pairE p v r t u a x *
      (lineMix p V c a x - conj (SoftRetarded.rescale r p.l (P (!a)) x))) := by
    apply (((plane_weight p v r t u a).mul (line_reg ha hv V a c)).sub
      (plane_reg (v:=v) (t:=t) (u:=u) hp a sh.pr)).congr
    intro x _
    simp only [Pi.sub_apply,Pi.mul_apply,planeE,mul_sub]
  rw [Pi.add_apply,← intervalIntegral.integral_add
    ((plane_reg (v:=v) (t:=t) (u:=u) hp a sh.pr).mono (InIn.negInterval c.ha c.hb)).intervalIntegrable
    (n.mono (InIn.negInterval c.ha c.hb)).intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hc] at hx
  simp only [endE h hp ha hv sh V eq a hx,planeE]
  ring

theorem ordered_E_of : OrderedE p (f 0) K X v r t u := by
  obtain ⟨a,A,t₁,j₁⟩ := branch_E h hp ha hv sh m V eq j true
  obtain ⟨b,B,s,j₂⟩ := branch_E h hp ha hv sh m V eq j false
  refine ⟨a,b,_,(t₁.add s).scale (Triangle.norm r t u),?_⟩
  apply reads_window ((j₁.add j₂).scale _)
  intro c _
  simp only [integralE,Fintype.sum_bool,Pi.smul_apply,smul_eq_mul,Pi.add_apply,valueE]

end MWZ.ExchangeSurface

namespace MWZ.ExchangeSurface
open MWZ.Window MWZ.External MWZ.ExchangeBox MWZ.Attach MWZ.Spectrum MWZ.ExchangeAbel
variable {p : Model} {B : ℂ} {K : Mom} {r t u v : ℝ} {X : ℝ → Mom}

def sumE (p : Model) (B : ℂ) (X : ℝ → Mom) (r t u q e : ℝ) :=
  exterior p B X r t u q e + exterior p B (cycle ∘ X) t u r q e +
  exterior p B (cycle ∘ cycle ∘ X) u r t q e

def placedE (p : Model) (B : ℂ) (K : Mom) (v r t u : ℝ) (c : Cutoffs) :=
  integralE p B K v r t u c + integralE p B (cycle K) v t u r c +
  integralE p B (cycle (cycle K)) v u r t c

def AllE (p : Model) (B : ℂ) (K : Mom) (X : ℝ → Mom) (v r t u : ℝ) : Prop :=
  OrderedE p B K X v r t u ∧
  OrderedE p B (cycle K) (cycle ∘ X) v t u r ∧
  OrderedE p B (cycle (cycle K)) (cycle ∘ cycle ∘ X) v u r t ∧
  ∃ A, Terminal (sumE p B X r t u) v A ∧ SK.Reads (placedE p B K v r t u) A

lemma all_E_of (a : OrderedE p B K X v r t u)
    (b : OrderedE p B (cycle K) (cycle ∘ X) v t u r)
    (c : OrderedE p B (cycle (cycle K)) (cycle ∘ cycle ∘ X) v u r t) :
    AllE p B K X v r t u := by
  obtain ⟨A,ta,ka⟩ := a.2.2
  obtain ⟨B,tb,kb⟩ := b.2.2
  obtain ⟨C,tc,kc⟩ := c.2.2
  exact ⟨a,b,c,_,(ta.add tb).add tc,(ka.add kb).add kc⟩

end MWZ.ExchangeSurface
