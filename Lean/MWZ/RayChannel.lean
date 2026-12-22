module
public import MWZ.RayTree4
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The estimate is uniform over the soft interval, all routings, both orientations and every SK assignment. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

open MWZ.Window.Split
variable {K k : Mom} {θ σ : ℝ} (w : Cutoffs) (h : Allowed θ θ) (p : Model) (B : Balanced K σ)
lemma sameRoute (m : SameLegs K k) {i : Item} (hi : i∈collapsed) :
    SameLegs (i.reroute K) (i.reroute k) := by
  intro n hn
  apply m
  have hr := (Window.Late.routes i hi).1
  rcases i with ⟨r,q,b⟩
  simp only [plain,pairB,pairC,List.nil_append,List.cons_append,List.mem_cons,
    List.not_mem_nil,or_false] at hr
  change r.getD n n < 4
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> interval_cases n <;> decide

include B
lemma balanceRoute {i : Item} (hi : i∈collapsed) : Balanced (i.reroute K) σ := by
  have hr := (Window.Late.routes i hi).1
  refine ⟨reroute hi B.pos,?_,?_,?_,?_⟩
  all_goals
    rcases i with ⟨r,q,b⟩
    simp only [plain,pairB,pairC,List.nil_append,List.cons_append,List.mem_cons,
      List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Item.reroute,List.getD,B.left,B.right,B.low,B.high]

include h
lemma all_signs (q : Bool) (i : Pick) :
    Lips K σ (fun k s e δ => Sector.full w θ p k s e δ q i) := by
  have empty : Lips K σ (fun _ _ _ _ => 0) := ⟨0,le_rfl,by intros; simp⟩
  cases i with
  | a x y => exact Lips.sum (lips2 w h p q B x y)
  | b x y => exact Lips.sum (lips3 w h p q B x y)
  | c x y z =>
    cases z
    · exact Lips.sum (lips4 w h p q B x y)
    · exact empty
  | _ => exact empty

theorem channel {S : List Item} (hS : S ⊆ collapsed) :
    Lips K σ (fun k s e δ => Sector.sum w θ p k s e δ S) := by
  induction S with
  | nil =>
    simp only [Sector.sum,List.map_nil,List.sum_nil]
    exact ⟨0,le_rfl,by intros; simp⟩
  | cons i S ih =>
    have j := List.cons_subset.mp hS
    obtain ⟨C,c,F⟩ := all_signs w h p (balanceRoute B j.1) i.q i.d
    obtain ⟨D,d,G⟩ := ih j.2
    refine ⟨C+D,add_nonneg c d,?_⟩
    intro k s e δ f γ m hs hs' he hd hf hg
    simp only [Sector.sum,List.map_cons,List.sum_cons,add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (F (sameRoute m j.1) hs hs' he hd hf hg)
      (G m hs hs' he hd hf hg))
end MWZ.Pure
