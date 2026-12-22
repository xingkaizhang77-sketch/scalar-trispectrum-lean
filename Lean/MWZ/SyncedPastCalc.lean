module
public import MWZ.SyncedPastRate
/-! Primitive calculus for moving outer vertices. The lower endpoint of
every primitive is exactly the same T as in the amplitudes of its sources. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.SyncedPast
open MWZ.Window MWZ.Spectrum MWZ.External MWZ.ExchangeCharged MWZ.BDOrderBC MWZ.LogPlane
variable {a : Bool} {F G : Hol} {r s b : ℝ}
set_option maxHeartbeats 900000

variable {U V : Family}
lemma prim_plus (d : Differentiable ℂ F) (k : Differentiable ℂ G) :
    prim (fun z => F z + G z) = fun z => prim F z + prim G z := by
  have u (z) := (primitive d z).add (primitive k z)
  have l : deriv (fun z => prim F z + prim G z) = fun z => F z + G z :=
    funext fun z => (u z).deriv
  funext z
  have h := primitive_affine (show Differentiable ℂ (fun z => prim F z + prim G z)
    from fun z => (u z).differentiableAt) z
  rw [l,LogPlane.zero d,LogPlane.zero k,add_zero,add_zero] at h
  exact h.symm

lemma prim_minus (d : Differentiable ℂ F) (k : Differentiable ℂ G) :
    prim (fun z => F z - G z) = fun z => prim F z - prim G z := by
  rw [show (fun z => F z - G z) = fun z => F z + (-1) * G z by funext; ring,
    prim_plus d (k.const_mul (-1)),prim_multiple k]
  funext; ring

lemma prim_null : prim (fun _ => (0:ℂ)) = (fun _ => 0) := by
  simpa using prim_multiple (differentiable_const (c:=(1:ℂ)) (𝕜:=ℂ) (E:=ℂ)) 0

def running (a : Bool) (U : Family) : Family :=
  fun θ T z => prim (U θ T) z - prim (U θ T) (start a θ T)
def later (b : ℝ) (U : Family) : Family :=
  fun θ T z => prim (U θ T) (edge b) - prim (U θ T) z

lemma Err.running (h : Err a r U) (l : r<0) : Err a r (SyncedPast.running a U) := by
  induction h with
  | zero => apply (Err.zero).congr; intros; rw [SyncedPast.running,prim_null,sub_zero]
  | @plus U V u v x y =>
    apply (x.plus y).congr
    intro θ T z
    rw [SyncedPast.running,SyncedPast.running,SyncedPast.running,
      prim_plus (u.diff θ T) (v.diff θ T)]
    ring
  | @atom c G d s k n g i =>
    obtain ⟨H,hH,id⟩ : ∃ H, Grade a H s ∧ ∀ z w, H z - H w = prim G z - prim G w := by
      by_cases m : s<0
      · exact ⟨_,g.tail_bound m, fun _ _ => sub_sub_sub_cancel_right ..⟩
      exact ⟨_,by simpa only [max_eq_right (not_lt.mp m)] using g.primitive_bound,fun _ _ => rfl⟩
    have t := Err.atom (r:=r) (k.mul (trigger hH)) (i.trans_lt l) (fixed a 1) (by linarith)
    apply ((Err.atom k n hH i).sub t).congr
    intro θ T z
    rw [SyncedPast.running,prim_multiple g.diff,mul_one,←mul_sub,←mul_sub,id]

lemma Err.later (h : Err a r U) (b : ℝ) : Err a (max 0 r) (SyncedPast.later b U) := by
  induction h with
  | zero => apply (Err.zero).congr; intros; rw [SyncedPast.later,prim_null,sub_zero]
  | @plus U V u v x y =>
    apply (x.plus y).congr
    intro θ T z
    rw [SyncedPast.later,SyncedPast.later,SyncedPast.later,prim_plus (u.diff θ T) (v.diff θ T)]
    ring
  | @atom c G d s k n g i =>
    have t := Err.atom (r:=max 0 r) k n (fixed a (prim G (edge b))) (by
      linarith [le_max_left (0:ℝ) r])
    apply (t.sub (.atom k n g.primitive_bound (by
      rcases le_total 0 s with m|m
      · rw [max_eq_right m]; exact i.trans (le_max_right _ _)
      rw [max_eq_left m];linarith [le_max_left (0:ℝ) r]))).congr
    intro θ T z
    rw [SyncedPast.later,prim_multiple g.diff]

lemma Err.endAt (h : Err a r U) (d : Bool) (z : ℂ) :
    Err d 0 (fun θ T _ => U θ T z) := by
  induction h with
  | zero => exact .zero
  | plus _ _ x y => exact x.plus y
  | @atom c G j s k n _ _ => exact .atom k n (fixed d (G z)) (by linarith)

lemma Err.atFix (h : Err a r U) (z : ℂ) :
    ∀ᶠ θ in pos0, Tendsto (fun T => U θ T z) atBot (𝓝 0) := by
  induction h with
  | zero => exact .of_forall fun _ => tendsto_const_nhds
  | plus _ _ x y =>
    filter_upwards [x,y] with θ m n
    simpa only [add_zero] using m.add n
  | @atom c G j s k n _ _ =>
    filter_upwards [k.vanish n] with θ m
    simpa only [zero_mul] using m.mul_const (G z)

structure Tracks (a : Bool) (r : ℝ) (U : Family) (F : Hol) : Prop where
  grade : Grade a F r
  error : Err a r (fun θ T z => U θ T z - F z)

lemma static (h : Grade a F r) : Tracks a r (fun _ _ => F) F :=
  ⟨h, by simp only [sub_self]; exact .zero⟩

lemma Tracks.diff (h : Tracks a r U F) (θ T : ℝ) : Differentiable ℂ (U θ T) := by
  have u := (h.error.diff θ T).add h.grade.diff
  rwa [show (fun z => U θ T z - F z) + F = U θ T by funext; simp] at u

lemma Tracks.mono (h : Tracks a r U F) (l : r≤s) : Tracks a s U F :=
  ⟨h.grade.mono l,h.error.mono l⟩

lemma Tracks.congr (h : Tracks a r U F) (i : ∀ θ T z, U θ T z=V θ T z)
    (j : ∀ z, F z=G z) : Tracks a r V G :=
  ⟨h.grade.congr j,h.error.congr (fun θ T z => by rw [i,j])⟩

lemma Tracks.sub (h : Tracks a r U F) (g : Tracks a r V G) :
    Tracks a r (fun θ T z => U θ T z - V θ T z) (fun z => F z - G z) :=
  ⟨h.grade.sub g.grade,(h.error.sub g.error).congr (fun _ _ _ => by ring)⟩

lemma Tracks.mul (h : Tracks a r U F) (g : Tracks a s V G) :
    Tracks a (r+s) (fun θ T z => U θ T z * V θ T z) (fun z => F z * G z) :=
  ⟨h.grade.mul g.grade,((h.error.mul g.error).plus ((h.error.rmul g.grade).plus
    (g.error.lmul h.grade))).congr (fun _ _ _ => by ring)⟩

lemma Tracks.scale (h : Tracks a r U F) (c : ℂ) :
    Tracks a r (fun θ T z => c * U θ T z) (fun z => c * F z) :=
  ⟨h.grade.scale c,(h.error.scale c).congr (fun _ _ _ => mul_sub ..)⟩

lemma Tracks.time (h : Tracks a r U F) :
    Tracks a r (fun θ T => vol (U θ T)) (vol F) := by
  simpa only [zero_add] using! (static (etaBound a)).mul h

lemma Tracks.div_time (h : Tracks a r U F) (m : ℕ) :
    Tracks a r (fun θ T z => U θ T z / eta z ^ m) (fun z => F z / eta z ^ m) := by
  have t := h.mul (static ((fixed a 1).div_time m))
  rw [add_zero] at t
  exact t.congr (fun _ _ _ => by ring) (fun _ => by ring)

lemma Tracks.reflecting (h : Tracks (!a) r U F) :
    Tracks a r (fun θ T z => conj (U θ T (conj z))) (fun z => conj (F (conj z))) :=
  ⟨BDOrderBC.reflect h.grade,h.error.reflecting.congr (fun _ _ _ => map_sub ..)⟩

lemma Tracks.running (h : Tracks a r U F) (l : r<0) :
    Tracks a r (SyncedPast.running a U) (tail a F) := by
  have g := h.grade.tail_bound l
  have m := Err.atom (r:=r) (trigger g) l (fixed a 1) (by linarith)
  refine ⟨g,((h.error.running l).sub m).congr ?_⟩
  intro θ T z
  simp only [SyncedPast.running,prim_minus (h.diff θ T) h.grade.diff,BDOrderBC.tail]
  ring

lemma Tracks.later (h : Tracks a r U F) (b : ℝ) :
    Tracks a (max 0 r) (SyncedPast.later b U) (fun z => prim F (edge b) - prim F z) := by
  have g := (fixed a (prim F (edge b))).mono (le_max_left 0 r)
  refine ⟨g.sub h.grade.primitive_bound,(h.error.later b).congr ?_⟩
  intro θ T z
  simp only [SyncedPast.later,prim_minus (h.diff θ T) h.grade.diff]
  ring

lemma Tracks.endAt (h : Tracks a r U F) (d : Bool) (z : ℂ) :
    Tracks d 0 (fun θ T _ => U θ T z) (fun _ => F z) :=
  ⟨fixed d (F z), h.error.endAt d z⟩

lemma Tracks.atFix (h : Tracks a r U F) (z : ℂ) :
    ∀ᶠ θ in pos0, Tendsto (fun T => U θ T z) atBot (𝓝 (F z)) := by
  filter_upwards [h.error.atFix z] with θ g
  simpa only [sub_add_cancel,zero_add] using g.add_const (F z)

lemma Tracks.outer (h : Tracks a r U F) (l : r<0) (b : ℝ) :
    ∀ᶠ θ in pos0, Tendsto (fun T => contour a (U θ T) θ T b) atBot
      (𝓝 (tail a (vol F) (edge b))) := by
  filter_upwards [(h.time.running l).atFix (edge b)] with θ g
  apply g.congr
  intro T
  exact (contour_eq (h.time.diff θ T) a θ T b).symm

end MWZ.SyncedPast
