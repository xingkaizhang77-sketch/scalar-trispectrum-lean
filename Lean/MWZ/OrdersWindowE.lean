module
public import MWZ.OrdersWindowFinal
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Windowed
open MWZ.ExchangeSurface MWZ.ExchangeCarrier
open MWZ.Window MWZ.External MWZ.ExchangeBox MWZ.Attach MWZ.Spectrum MWZ.ExchangeAbel
open Clock.Bulk.SK
variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u₀ : Wave}
  {K : Mom} {r t u v : ℝ} {X : ℝ → Mom}
  (h : EOM p g pot f u₀) (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2)
  (sh : Shape K r t u) (m : PhysicalPath X K) (V : Vacuum r v)
  (eq : V.u = BD.Schlafli.mode r v)

variable (j : ∀ a : Bool, Stable (fun c => ∫ x in c.a..c.b,
    (-1/(x:ℂ))^4 * pairE p v r t u a x * (lineMix p V c a x -
      conj (SoftRetarded.rescale r p.l (P (!a)) x))) 0)

include h hp ha hv sh m eq j
lemma branch_left (a : Bool) :
    EndsE p (f 0) X a ∧ ∃ A, Terminal (fun q e => Attach.norm p * readE p (f 0) X a q e) v A ∧
      Stable (valueE p (f 0) K v a) A := by
  obtain ⟨A,f₁,f₂,f₃⟩ := physical_readE h hp ha sh m a hv
  refine ⟨f₁,_,f₂.scale _,?_⟩
  have wt : Harmonic (planeE p P v r t u a) := by
    intro d hd
    apply (((physicalE hp ha a sh m).ref d hd).2.1 v |>.const_mul (Attach.norm p)).congr
    filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy using
      (weighted_E hp ha sh a v d hy).symm
  have z := (strong (plane_reg hp a sh.pr) wt f₃).add (j a)
  rw [add_zero] at z
  apply Stable.congr z
  intro c hc
  have n : Bulk.Reg (fun x => (-1/(x:ℂ))^4 * pairE p v r t u a x *
      (lineMix p V c a x - conj (SoftRetarded.rescale r p.l (P (!a)) x))) := by
    apply (((plane_weight p v r t u a).mul (line_reg ha hv V a c)).sub
      (plane_reg (v:=v) (t:=t) (u:=u) hp a sh.pr)).congr
    intro x _
    simp only [Pi.sub_apply,Pi.mul_apply,planeE,mul_sub]
  rw [← intervalIntegral.integral_add
    ((plane_reg (v:=v) (t:=t) (u:=u) hp a sh.pr).mono (InIn.negInterval c.ha c.hb)).intervalIntegrable
    (n.mono (InIn.negInterval c.ha c.hb)).intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hc] at hx
  simp only [endE h hp ha hv sh V eq a hx,planeE]
  ring


omit j in
theorem e_witness (hx : r<t+u) : ∃ A, Stable (integralE p (f 0) K v r t u) A := by
  have v' := Windowed.joint hp ha sh hx V eq hv
  obtain ⟨_,_,_,j₁⟩ := branch_left h hp ha hv sh m V eq v' true
  obtain ⟨_,_,_,j₂⟩ := branch_left h hp ha hv sh m V eq v' false
  refine ⟨_,Stable.congr ((j₁.add j₂).scale (Triangle.norm r t u)) ?_⟩
  intro c _
  simp only [integralE,Fintype.sum_bool,valueE]

end MWZ.Orders.Windowed
