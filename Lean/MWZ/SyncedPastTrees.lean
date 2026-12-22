module
public import MWZ.SyncedPastAngle
/-! Apply the restricted contour estimate separately to each ordered
two-, three-, and four-vertex graph with its own SK labels. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.SyncedPast
namespace Exact
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure
set_option maxHeartbeats 1100000
section
variable {θ φ A : ℝ} (h : Allowed θ φ) (hA : 0≤A)
include h hA
theorem two (w : Cutoffs) (a b : Bool) {s m : ℝ} (hm : m≠0) (hs : 0<s) (P : ∀ {v : ℝ}, 0<v → Ray.profile v m A) {F G : SourceFn}
    (hF : Held w.b θ φ a F (budget w.b θ A s))
    (hG : Held w.b θ φ b G (budget w.b θ A s)) :
    Restricted (n:=2) w θ φ (fun {_} g y => twoBody g a b s m F G (y 0) (y 1)) := by
  obtain ⟨A,nA,uA⟩ := hF
  obtain ⟨B,nB,uB⟩ := hG
  apply cutLift (C:=A*B) _ _ _ _ _ _ (fun _ => rfl) (by positivity)
  · intro u hu y hy
    apply (est2 h hm hA P a b hs F G (hy 0 (mem_univ _)) (hy 1 (mem_univ _))).trans
    rw [hu]
    gcongr <;> first
      | solve | unfold weight; repeat' first | exact (ok hA _ _ _ _) | exact norm_nonneg _ | apply mul_nonneg
      | exact uA u hu _ (hy 0 (mem_univ _))
      | exact uB u hu _ (hy 1 (mem_univ _))
  · intro u g
    exact two_reg g a b s m F G 0 1
  · intro y
    exact Pure.double w θ φ a b s m F G (y 0) (y 1)

theorem three (w : Cutoffs) (a b c : Bool) {s m r : ℝ} (hm : m≠0) (hs : 0<s) (hr : 0<r) (P : ∀ {v : ℝ}, 0<v → Ray.profile v m A) {F G J : SourceFn}
    (hF : Held w.b θ φ a F (budget w.b θ A s))
    (hG : Held w.b θ φ b G (fun z => budget w.b θ A s z * budget w.b θ A r z))
    (hJ : Held w.b θ φ c J (budget w.b θ A r)) :
    Restricted (n:=3) w θ φ (fun {_} g y => threeBody g a b c s m r F G J y) := by
  obtain ⟨A,nA,uA⟩ := hF
  obtain ⟨B,nB,uB⟩ := hG
  obtain ⟨D,nD,uD⟩ := hJ
  apply cutLift (C:=A*B*D) _ _ _ _ _ _ (fun _ => rfl) (by positivity)
  · intro u hu y hy
    apply (est3 h hm hA P a b c hs hr F G J y hy).trans
    rw [hu]
    gcongr <;> first
      | solve | unfold weight; repeat' first | exact (ok hA _ _ _ _) | exact norm_nonneg _ | apply mul_nonneg
      | exact uA u hu _ (hy 0 (mem_univ _))
      | exact uB u hu _ (hy 1 (mem_univ _))
      | exact uD u hu _ (hy 2 (mem_univ _))
  · intro u g
    exact ((node_reg g a F 0).mul (two_reg g b c r m G J 1 2)).mul (bond_reg g a b s m 0 1)
  · intro y
    exact ((Pure.single w θ φ a F (y 0)).mul (Pure.double w θ φ b c r m G J (y 1) (y 2))).mul
      (Pure.line w θ φ a b s m (y 0) (y 1))

theorem four (w : Cutoffs) (a b c d : Bool) {s m k r : ℝ} (hm : m≠0) (hs : 0<s) (hk : 0<k) (hr : 0<r) (P : ∀ {v : ℝ}, 0<v → Ray.profile v m A) {F G J K : SourceFn}
    (hF : Held w.b θ φ a F (fun z => budget w.b θ A s z * budget w.b θ A k z))
    (hG : Held w.b θ φ b G (fun z => budget w.b θ A s z * budget w.b θ A r z))
    (hJ : Held w.b θ φ c J (budget w.b θ A k))
    (hK : Held w.b θ φ d K (budget w.b θ A r)) :
    Restricted (n:=4) w θ φ (fun {_} g y => fourBody g a b c d s m k r F G J K y) := by
  obtain ⟨A,nA,uA⟩ := hF
  obtain ⟨B,nB,uB⟩ := hG
  obtain ⟨D,nD,uD⟩ := hJ
  obtain ⟨E,nE,uE⟩ := hK
  apply cutLift (C:=A*B*D*E) _ _ _ _ _ _ (fun _ => rfl) (by positivity)
  · intro u hu y hy
    apply (est4 h hm hA P a b c d hs hk hr F G J K y hy).trans
    rw [hu]
    gcongr <;> first
      | solve | unfold weight; repeat' first | exact (ok hA _ _ _ _) | exact norm_nonneg _ | apply mul_nonneg
      | exact uA u hu _ (hy 0 (mem_univ _))
      | exact uB u hu _ (hy 1 (mem_univ _))
      | exact uD u hu _ (hy 2 (mem_univ _))
      | exact uE u hu _ (hy 3 (mem_univ _))
  · intro u g
    exact ((two_reg g a c k m F J 0 2).mul (two_reg g b d r m G K 1 3)).mul (bond_reg g a b s m 0 1)
  · intro y
    exact ((Pure.double w θ φ a c k m F J (y 0) (y 2)).mul (Pure.double w θ φ b d r m G K (y 1) (y 3))).mul
      (Pure.line w θ φ a b s m (y 0) (y 1))


end
open MWZ.Window.Split
variable (w : Cutoffs) {θ φ : ℝ} (h : Allowed θ φ) (p : Model) {k : Mom} {s e δ : ℝ} (q : Bool)

include h
theorem cutTerm (hm : p.m≠0) (hs : 0<s) (hk : Room k s) (he : 0≤e) (hd : 0≤δ) (i : Pick) :
    Tendsto (fun x => LogPlane.graph (piece (clip w x) θ φ) p k s e δ q i) atBot
      (𝓝 (full w θ p k s e δ q i)) := by
  obtain ⟨A,hA,P⟩ := Ray.uniform hm
  obtain ⟨l,r⟩ := Pure.rates_nn k he hd
  have u := hk.legs 0 (by decide)
  have j := hk.legs 1 (by decide)
  have z := hk.legs 2 (by decide)
  have v := hk.legs 3 (by decide)
  have f : 3*s < 4*(mag (k 0)+mag (k 1)) := by linarith [hk.first]
  have g : 3*s < 4*(mag (k 2)+mag (k 3)) := by linarith [hk.second]
  cases i with
  | a X Y =>
    simp only [LogPlane.graph,Sector.full]
    exact tendsto_finsetSum Finset.univ fun a _ => (Exact.two h hA w (a 0) (a 1) hm hs P
      (left h hA p (a 0) q l u j X f) (left h hA p (a 1) (!q) r z v Y g)).2
  | b X Y =>
    simp only [LogPlane.graph,Sector.full]
    exact tendsto_finsetSum Finset.univ fun a _ => (Exact.three h hA w (a 0) (a 1) (a 2) hm hs v P
      (left h hA p (a 0) q l u j X f) (mid h hA p (a 1) r z hk.second)
      (last h hA p (a 2) (!q) r v Y)).2
  | c X Y Z =>
    cases Z
    · simp only [LogPlane.graph,Sector.full]
      exact tendsto_finsetSum Finset.univ fun a _ => (Exact.four h hA w (a 0) (a 1) (a 2) (a 3) hm hs j v P
        (mid h hA p (a 0) l u hk.first) (mid h hA p (a 1) r z hk.second)
        (last h hA p (a 2) q l j X) (last h hA p (a 3) (!q) r v Y)).2
    · exact tendsto_const_nhds
  | _ => exact tendsto_const_nhds

theorem cutAll (hm : p.m≠0) (hs : 0<s) (hk : Fits k s) (he : 0≤e) (hd : 0≤δ)
    {S : List Item} (hS : S ⊆ collapsed) :
    Tendsto (fun x => LogPlane.channel (piece (clip w x) θ φ) p k s e δ S) atBot
      (𝓝 (Sector.sum w θ p k s e δ S)) := by
  induction S with
  | nil => simp only [LogPlane.channel,Sector.sum,List.map_nil,List.sum_nil]; exact tendsto_const_nhds
  | cons i S ih =>
    have j := List.cons_subset.mp hS
    simp only [LogPlane.channel,Sector.sum,List.map_cons,List.sum_cons]
    exact (cutTerm w h p i.q hm hs (hk.2 _ j.1) he hd i.d).add (ih j.2)


end Exact
end MWZ.SyncedPast
