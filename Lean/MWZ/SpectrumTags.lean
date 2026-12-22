module
public import MWZ.SpectrumEmit
/-! The three direct assignments and both placements of both mixings. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.FiniteCollapsed
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j)
  (q : Bool) {e : ℝ}

def arm (i j : Vec) (e : ℝ) (k l : Vec) : Tag → ℝ → ℂ
  | .inl x => orderedArm w p q i j e
      (fun h => Split.direct p (Mean.up h k) (Mean.up h l) (!q) x) 0
  | .inr (false,y) => orderedArm w p q i j e
      (fun h => Split.mixed p (Mean.up h k) (Mean.up h l) (!q) y) 0
  | .inr (true,y) => orderedArm w p q i j e
      (fun h => Split.mixed p (Mean.up h l) (Mean.up h k) (!q) y) 0

variable {k l : Vec} (hk : 0 < mag k) (hl : 0 < mag l)
include hk hl in
theorem factor {h : ℝ} (hh : 0<h) (u : w.a ≤ h*w.b) (eq : mag i = mag j) (z : Tag) :
    arm w p q i j e k l z h = moved w p hi hj q e k l z h - (h:ℂ)^(9/2:ℂ) *
      ∑ b : Bool, wave p q b h * (left p hj q w.a b * closeTag w p k l (!q) (index p.m (!b)) e z h) := by
  have m {s t : Vec} (hs : 0<mag s) (ht : 0<mag t) (y : Bool) :=
    isolate w p hi hj q e 0 (fun h => Split.mixed p (Mean.up h s) (Mean.up h t) (!q) y)
      (Split.mixed p s t (!q) y) hh eq (mix_reg _ p _ _ (Mean.pos hh ht) _ _)
      (mix_reg _ p _ _ ht _ _) (Mean.two _ hh (Span.ordered w hh u))
        (fun a t' v => Mean.mixed p hh hs ht (!q) y a t'
          ((v 0 (mem_univ _)).2.trans_lt (back w h).hb)
          ((v 1 (mem_univ _)).2.trans_lt (back w h).hb))
  rcases z with x|⟨_|_,y⟩
  · exact isolate w p hi hj q e 0 (fun h => Split.direct p (Mean.up h k) (Mean.up h l) (!q) x)
      (Split.direct p k l (!q) x) hh eq (direct_reg _ p _ _ _ _) (direct_reg _ p _ _ _ _)
      (fun f _ => Mean.one _ hh (Span.ordered w hh u) f) (fun a t v =>
        Mean.direct p hh hk hl (!q) x a t ((v 0 (mem_univ _)).2.trans_lt (back w h).hb))
  · exact m hk hl y
  · exact m hl hk y

lemma zero_arm {h : ℝ} (hh : 0<h) (z : Tag) :
    arm w p q i j 0 k l z h = ∑ x, outsideTag (phys w hh) p (Mean.up h k) (Mean.up h l)
      (!q) z (clean (phys w hh) p i j q x) := by
  rcases z with x|⟨_|_,y⟩ <;> simp only [arm,orderedArm,dite_eq_left hh,zero_div,
    no_damping,outsideTag]

include hk hl hi hj in
theorem fixed_arm {h : ℝ} (hh : 0<h) (eq : mag i = mag j) (z : Tag) :
    Tendsto (fun e => arm w p q i j e k l z h) (𝓝[>] 0) (𝓝 (arm w p q i j 0 k l z h)) := by
  have r : Tendsto (fun e => e/h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).div_const h
    · filter_upwards [self_mem_nhdsWithin] with e he using div_pos he hh
  rw [zero_arm w p q hh z]
  rcases z with a|⟨_|_,y⟩ <;> simp only [arm,orderedArm,dite_eq_left hh,outsideTag] <;>
    apply tendsto_finsetSum <;> intro x _ <;>
    have v := fun b => Mean.clean_cont (phys w hh) p hi hj q b eq x
  · exact (removal _ 0 (direct_reg _ p _ _ _ _) v).comp r
  · exact (removal _ 0 (mix_reg _ p _ _ (Mean.pos hh hl) _ _) v).comp r
  · exact (removal _ 0 (mix_reg _ p _ _ (Mean.pos hh hk) _ _) v).comp r
end MWZ.Spectrum
