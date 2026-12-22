module
public import MWZ.LocalPhysical
open Complex MeasureTheory Filter Set Clock Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Local
open Original.Bridge MWZ.Window.Split Clock.AppendixA MWZ.Window MWZ.Moving
variable (P : Model)
theorem rectangle_result (ha : P.α ≠ 0)
    {k₁ k₂ k₃ k₄ ks : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃)
    (h₄ : 0 < k₄) (hs : 0 < ks) :
    Evaluates (fun e r => ↑(hardScale k₁ k₂ * hardScale k₃ k₄) * Ray.four
      (Split.endpoint P true (-P.m)) (Split.endpoint P true P.m)
      P.l P.m |Real.log ((k₃+k₄)/(k₁+k₂))| (mixedPower P.m (k₁+k₂) (k₃+k₄) ks) e r)
      (TeX.collapsedFinite P.α P.Λ P.c P.l P.m k₁ k₂ k₃ k₄ ks) := by
  have hm : 0 < P.m := Action.mu_pos P.principal
  have f := Ray.bulk_coeff P ha (neg_sq P.m)
  have g := Ray.bulk_coeff P ha (v := P.m) rfl
  rw [← sub_eq_add_neg] at f
  rw [← Paper.FiniteMatch.collapsed_eq]
  apply Ray.transfer
  simp only [AppendixA.signal,← AppendixA.assemble,
    ← normalization P.α P.Λ P.m k₁ k₂ k₃ k₄ P.scale_pos hm h₁ h₂ h₃ h₄,
    mixedPower_eq P.m _ _ ks (add_pos h₁ h₂) (add_pos h₃ h₄) hs,ofReal_mul,mul_assoc]
  have t := (Original.Bridge.products _ _ P.l P.m |Real.log ((k₃+k₄)/(k₁+k₂))|
    (mixedPower P.m (k₁+k₂) (k₃+k₄) ks) _ _ hm (by simp [MWZ.Window.Split.endpoint,freq,sub_eq_add_neg]) rfl f g).scale
      (↑(hardScale k₁ k₂ * hardScale k₃ k₄):ℂ)
  rw [both_scales,mixedPower_eq P.m _ _ ks (add_pos h₁ h₂) (add_pos h₃ h₄) hs] at t
  rw [← hardScale_eq _ _ _ _ _ _ (add_pos h₁ h₂) (add_pos h₃ h₄)]
  simpa only [ofReal_mul,mul_assoc,mul_left_comm,mul_comm] using t

theorem matched (j l : Vec) (hj : 0 < mag j) (hl : 0 < mag l) (ha : P.α ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    foldedValue P j l s = paper P j l s := by
  have a : Evaluates (fun e r => Ray.rectangle P e r s (mag j) (mag l))
      (foldedValue P j l s) :=
    sewing (A := fun q e r => Ray.dataAt P e r s (mag j) q)
      (B := fun q e r => Ray.dataAt P e r s (mag l) q)
      (X := answer P s j) (Y := answer P s l)
      (fun q => ray_side P q hj s) (fun q => ray_side P q hl s) _
  apply unique_value a
  apply (rectangle_result P ha hj hj hl hl hs).congr
  intro e r _ _
  rw [Ray.rectangle_eq P e r hj hl hs]
end MWZ.Local
