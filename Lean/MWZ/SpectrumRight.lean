module
public import MWZ.SpectrumMatch
/-! Read the infinite-past, damped right moments in exactly the same
normalization as the earlier finite-cutoff proof. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.FiniteCollapsed MWZ.Moving
variable {n : ℕ} (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j)
    (q : Bool) (v : ℝ)

def raw (G : Weight n) (r : Fin n) (v : ℝ) (a : Signs n) (y : Times n) :=
  G a y * Bulk.power (Δ v) (y r)
def openEnd (G : Weight n) (r : Fin n) (v : ℝ) (e x : ℝ) :=
  ∑ a, full (raw G r v a) e x

lemma moment_reg {G : Weight n} (r : Fin n) (f : ∀ w, acceptable w G) (a : Signs n) (w : Cutoffs) :
    ContinuousOn (raw G r v a) (box w n) := (f w a).mul (power_reg w v r)

lemma match_end {G : Weight n} (r : Fin n) (f : ∀ w, acceptable w G)
    (u : ∀ a, Uniform (G a)) :
    Matches (fun w => ∑ a, moment w G r v a) (openEnd G r v) := by
  exact Matches.sum (A := fun a => integral (raw G r v a))
    (B := fun a => full (raw G r v a))
    fun a => single_match r (moment_reg v r f a) ((u a).mul (power r v))

def rightEnd (i j : Vec) (q : Bool) (v : ℝ) : Tag → InIn.Reg
  | .inl x => openEnd (Split.direct p i j q x) 0 v
  | .inr (false,y) => openEnd (Split.mixed p i j q y) 0 v
  | .inr (true,y) => openEnd (Split.mixed p j i q y) 0 v

def right (i j : Vec) (q : Bool) (v : ℝ) (e x : ℝ) := ∑ z, rightEnd p i j q v z e x

include hi hj
lemma match_tag (z : Tag) :
    Matches (fun w => rightValue w p i j q v z) (rightEnd p i j q v z) := by
  rcases z with x|⟨_|_,y⟩
  · exact match_end v 0 (fun w => direct_reg w p i j q x) (direct_growth p hj hi q x)
  · exact match_end v 0 (fun w => mix_reg w p i j hj q y) (mixed_growth p hj hi q y)
  · exact match_end v 0 (fun w => mix_reg w p j i hi q y) (mixed_growth p hi hj q y)

theorem evaluate (eq : mag i = mag j) (hz : i+j=0) (u : Bool) :
    Evaluates (right p i j q (index p.m u)) (sumAt (index p.m u) (out p j q)) := by
  apply (Matches.sum (A := fun z w => rightValue w p i j q (index p.m u) z)
    (B := rightEnd p i j q (index p.m u)) (match_tag p hi hj q _)).read
  have h := (Local.read_fp p i j q hj eq hz true u).add (Local.read_fp p i j q hj eq hz false u)
  suffices a : (fun w => ∑ z, rightValue w p i j q (index p.m u) z) =
      (fun w => Local.fp p i j q w true (index p.m u)) +
      (fun w => Local.fp p i j q w false (index p.m u)) by rw [a];exact h
  funext w
  have e := Local.edge_sum p i j q w (index p.m u)
  simp only [right_eq,Local.fp,Pi.add_apply,sumAt] at e ⊢
  linear_combination -e
end MWZ.Spectrum
