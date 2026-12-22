module
public import MWZ.SpectrumRight
/-! At fixed negative closing time the moments entering h^(9/2)
need ordinary convergence on the expanding window. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span
variable (w : Cutoffs) {n : ℕ} (v : ℝ) {G : Weight n} {e : ℝ}

lemma growing {F : Times n → ℂ} (g : Integrable F (Window.base (past w.b) n)) :
    Tendsto (fun h => integral F (back w h)) (𝓝[>] 0)
      (𝓝 (∫ y, F y ∂Window.base (past w.b) n)) := by
  unfold integral
  simp_rw [← crop]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ g.norm ?_
  · exact .of_forall fun h => g.aestronglyMeasurable.indicator (box_ms _)
  · refine .of_forall fun h => Eventually.of_forall fun y => ?_
    by_cases z : y ∈ box (back w h) n
    · rw [indicator_of_mem z]
    · rw [indicator_of_notMem z,norm_zero];exact norm_nonneg _
  · filter_upwards [supp _ w.hb] with y hy
    exact tendsto_const_nhds.congr' ((enters w y hy).mono fun h z =>
      (indicator_of_mem z F).symm)

def closeEnd (G : Weight n) (r : Fin n) (v e h : ℝ) :=
  ∑ a, Split.moment (back w h) (damp e G) r v a

lemma grow_end (r : Fin n) (f : ∀ w, acceptable w G) (u : ∀ a, Uniform (G a)) (he : 0<e) :
    Tendsto (closeEnd w G r v e) (𝓝[>] 0) (𝓝 (openEnd G r v e (-w.b))) := by
  unfold closeEnd openEnd
  apply tendsto_finsetSum
  intro a _
  have g := integrable (moment_reg v r f a) ((u a).mul (power r v)) he (neg_pos.mpr w.hb)
  rw [neg_neg] at g
  simpa only [Split.moment,integral,full,neg_neg,weighted,raw,damp,mul_assoc] using growing w g

variable (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j) (q : Bool)
def closeTag (i j : Vec) (q : Bool) (v e : ℝ) : Tag → ℝ → ℂ
  | .inl x => closeEnd w (Split.direct p i j q x) 0 v e
  | .inr (false,y) => closeEnd w (Split.mixed p i j q y) 0 v e
  | .inr (true,y) => closeEnd w (Split.mixed p j i q y) 0 v e

include hi hj in
theorem grow_tag (he : 0<e) (z : Tag) :
    Tendsto (closeTag w p i j q v e z) (𝓝[>] 0)
      (𝓝 (rightEnd p i j q v z e (-w.b))) := by
  rcases z with x|⟨_|_,y⟩
  · exact grow_end w v 0 (fun w => direct_reg w p i j q x) (direct_growth p hj hi q x) he
  · exact grow_end w v 0 (fun w => mix_reg w p i j hj q y) (mixed_growth p hj hi q y) he
  · exact grow_end w v 0 (fun w => mix_reg w p j i hi q y) (mixed_growth p hi hj q y) he

include hi hj in
theorem grow (he : 0<e) :
    Tendsto (fun h => ∑ z, closeTag w p i j q v e z h) (𝓝[>] 0)
      (𝓝 (right p i j q v e (-w.b))) :=
  tendsto_finsetSum Finset.univ fun z _ => grow_tag w v p hi hj q he z
end MWZ.Spectrum
