module
public import MWZ.SyncedPastOrdered
/-! Fixed late surface, fixed nonzero momenta. The past comparison is
strong enough to remove the tilt BEFORE the common late surface. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.SyncedPast
open MWZ.Window MWZ.Spectrum MWZ.External MWZ.ExchangeCharged MWZ.BDOrderBC MWZ.LogPlane
variable {a : Bool} {F G : Hol} {r s b : ℝ}
set_option maxHeartbeats 900000

variable {U V : Family} {X Y Z W : Orders.Field} {p : Model}

def Same (b : ℝ) (X Y : Orders.Field) : Prop :=
  ∀ᶠ θ in pos0, ∃ z : ℂ, Tendsto (fun T => X θ (T,b)) atBot (𝓝 z) ∧
    Tendsto (fun T => Y θ (T,b)) atBot (𝓝 z)

lemma Same.bin (h : Same b X Y) (k : Same b Z W)
    {f : ℂ → ℂ → ℂ} (l : Continuous (fun z : ℂ × ℂ => f z.1 z.2)) :
    Same b (fun θ w => f (X θ w) (Z θ w)) (fun θ w => f (Y θ w) (W θ w)) := by
  filter_upwards [h,k] with θ u v
  obtain ⟨m,i,j⟩ := u
  obtain ⟨n,g,t⟩ := v
  exact ⟨f m n,l.continuousAt.tendsto.comp (i.prodMk_nhds g),
    l.continuousAt.tendsto.comp (j.prodMk_nhds t)⟩

lemma Same.add (h : Same b X Y) (k : Same b Z W) :
    Same b (fun θ w => X θ w + Z θ w) (fun θ w => Y θ w + W θ w) :=
  h.bin k (f:=(·+·)) (by fun_prop)
lemma Same.sub (h : Same b X Y) (k : Same b Z W) :
    Same b (fun θ w => X θ w - Z θ w) (fun θ w => Y θ w - W θ w) :=
  h.bin k (f:=(·-·)) (by fun_prop)
lemma Same.mul (h : Same b X Y) (k : Same b Z W) :
    Same b (fun θ w => X θ w * Z θ w) (fun θ w => Y θ w * W θ w) :=
  h.bin k (f:=(·*·)) (by fun_prop)
lemma const (b : ℝ) (f : ℝ → ℂ) : Same b (fun _ w => f w.2) (fun _ w => f w.2) :=
  .of_forall fun _ => ⟨f b,tendsto_const_nhds,tendsto_const_nhds⟩

lemma Same.scale (h : Same b X Y) (c : ℂ) :
    Same b (fun θ w => c * X θ w) (fun θ w => c * Y θ w) :=
  (const b (fun _ => c)).mul h
lemma Same.average (h : Same b X Y) (k : Same b Z W) :
    Same b (fun θ w => General.average2 (X θ w) (Z θ w))
      (fun θ w => General.average2 (Y θ w) (W θ w)) :=
  (h.add k).scale _

lemma exact_same (h : Rel X Y) (hb : b<0) : Same b Y Y := by
  filter_upwards [h] with θ t
  obtain ⟨w,_,j⟩ := t b hb
  exact ⟨w,j,j⟩

def physical (X : Orders.Field) (v : ℂ) : Prop :=
  Orders.Three future pos0 atBot (fun b θ T => X θ (T,b)) v

lemma transfer {v : ℂ} (h : physical X v) (k : ∀ᶠ b in future, Same b Y X) :
    physical Y v := by
  obtain ⟨L,m,t⟩ := h
  refine ⟨L,m,?_⟩
  filter_upwards [t,k] with b u j
  obtain ⟨V,i,r⟩ := u
  refine ⟨V,i,?_⟩
  filter_upwards [j,r] with θ j y
  obtain ⟨w,x,z⟩ := j
  rw [tendsto_nhds_unique y z]
  exact x

def drawn (a : Bool) (U : ℝ → Family) : Orders.Field :=
  fun θ w => BDOrderBC.contour a (U w.2 θ w.1) θ w.1 w.2

lemma contour_same {H : ℝ → Family} {Y : Orders.Field} (h : Tracks a r (H b) F)
    (hr : r<0) (j : ∀ᶠ θ in pos0, ∀ T, Y θ (T,b) = BDOrderBC.contour a F θ T b) :
    Same b (drawn a H) Y := by
  filter_upwards [h.outer hr b,(static h.grade).outer hr b,j] with θ t v m
  exact ⟨_,t,v.congr (fun T => (m T).symm)⟩

open MWZ.CommonTransport (Kernel bend extension)
lemma via_extension {H : ℝ → Family} {B : Kernel} (m : CommonEnd.Fits a B)
    (hb : b<0) (h : Tracks a r (H b) F) (hr : r<0)
    (e : ∀ u>0, ∀ x≤b, B u b x = damping u (-x) * F (edge x)) :
    Same b (drawn a H) (bend a B) := by
  refine contour_same h hr (.of_forall fun θ T => ?_)
  simp only [CommonTransport.bend,(m b hb).2.2 F h.grade.diff e]

end MWZ.SyncedPast
