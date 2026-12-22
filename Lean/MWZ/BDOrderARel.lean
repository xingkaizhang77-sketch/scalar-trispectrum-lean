module
public import MWZ.BDOrderADensity

/-! Fixed negative observation end.  The Abel boundary value is taken
before that end moves.  The averaged primitive has a surface term
which must be included before sending the Abel parameter to zero. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA.Native
open MWZ.LogPlane MWZ.Window MWZ.BDOrderBC MWZ.Spectrum
set_option maxHeartbeats 500000

variable {X Y Z W : Orders.Field}

lemma plus (f : Rel X Z) (g : Rel Y W) :
    Rel (fun e w => X e w + Y e w) (fun θ w => Z θ w + W θ w) :=
  f.bin g (f:=(· + ·)) (by fun_prop)

lemma minus (f : Rel X Z) (g : Rel Y W) :
    Rel (fun e w => X e w - Y e w) (fun θ w => Z θ w - W θ w) :=
  f.bin g (f:=(· - ·)) (by fun_prop)

lemma times (f : Rel X Z) (g : Rel Y W) :
    Rel (fun e w => X e w * Y e w) (fun θ w => Z θ w * W θ w) :=
  f.bin g (f:=(· * ·)) (by fun_prop)

lemma scale (f : Rel X Z) (c : ℂ) :
    Rel (fun e w => c * X e w) (fun θ w => c * Z θ w) :=
  times (BDOrderBC.constant (fun _ => c)) f

lemma mean2 (f : Rel X Z) (g : Rel Y W) :
    Rel (fun e w => General.average2 (X e w) (Y e w))
        (fun θ w => General.average2 (Z θ w) (W θ w)) := scale (plus f g) _

lemma modify (h : Rel X Z) (c : ℝ → Wave)
    (u : ∀ t, t<0 → Tendsto (fun e => c e t) pos0 (𝓝 0))
    (v : ∀ e T b : ℝ, T<0 → b<0 → Y e (T,b) = X e (T,b) + c e b) : Rel Y Z := by
  filter_upwards [h] with θ f
  intro t ht
  obtain ⟨x,⟨L,y,z⟩,j⟩ := f t ht
  refine ⟨x,⟨fun e => L e + c e t, by simpa only [add_zero] using y.add (u t ht),?_⟩,j⟩
  filter_upwards [z] with e a
  exact (a.add_const _).congr' ((eventually_lt_atBot (0:ℝ)).mono fun T hT => (v e T t hT ht).symm)

lemma charge {a : Bool} {z : ℝ} {D : Wave} (m : Admits a z D) (hz : z<0) (C : Wave) :
    Rel (Orders.quantity (fun x => D (-x)) C)
      (fun θ w => BDOrderBC.contour a (extend D) θ w.1 w.2 + C (-w.2)) := by
  have eq : Orders.quantity (fun x => D (-x)) C =
      (fun e w => (∫ t in w.1..w.2, damping e (-t) * D t) + C (-w.2)) := by
    funext e w
    have g := intervalIntegral.integral_comp_neg (fun t => damping e t * D (-t))
      (a:=w.1) (b:=w.2)
    simp only [neg_neg] at g
    simp only [Orders.quantity,g]
  rw [eq]
  exact plus ((lifting m).rel hz) (BDOrderBC.constant fun b => C (-b))

variable (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j)
  (q a : Bool) (v : ℝ)

def realFlat (p : Model) (j : Vec) (q a : Bool) (v : ℝ) :=
  Orders.mean (fun w => Split.flatPart w p (mag j) q a v + Moving.localCT p j q a v w)

include hj in
theorem flat_rel : Rel (realFlat p j q a v) (flat p j q a v) := by
  let C := Orders.adjustedCT p j q a v
  apply modify (charge (flat_grade p hj q a v) (by linarith) C)
    (fun e t => (damping e (-t)-1) * C (-t))
  · intro t _
    have h : Continuous (fun e => (damping e (-t)-1) * C (-t)) := by unfold damping; fun_prop
    simpa [damping] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  intro e T b hT hb
  rw [realFlat,← funext (Orders.total_flat p q a v j)]
  simpa only [neg_neg] using Orders.weighted_id (Orders.smooth_hard p hj q a v)
    (C:=C) e (neg_pos.mpr hb) (neg_pos.mpr hT)

def realDirect (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) :=
  Orders.quantity (fun x => directFn p i j q a v (-x)) (General.counter p i j q a v)

include hi hj in
theorem direct_rel : Rel (realDirect p i j q a v) (direct p i j q a v) :=
  charge (direct_grade p hi hj q a v) (by linarith) _

variable {p} {P : Bool → Wave} (hp : External.Physical p P) (ha : p.α ≠ 0)
include hi hj hp ha

theorem nested_rel : Rel (Orders.A.mixed p i j q a v) (nested p i j q a v) := by
  apply modify ((lifting (mix_grade hi hj q a v hp ha)).rel (neg_lt_zero.mpr hi))
    (fun _ _ => 0) (fun _ _ => tendsto_const_nhds)
  intro e T b hT hb
  rw [add_zero]
  change (∫ x in T..b, General.innerDone p i j q a v e x) = _
  apply intervalIntegral.integral_congr
  intro x hx
  exact inner_agrees hj q a v hp i e (lt_of_le_of_lt hx.2 (max_lt hT hb))

theorem moved_rel : Rel (Orders.A.moved p i j q a v) (moved p i j q a v) :=
  minus (nested_rel hi hj q a v hp ha)
    (nested_rel (by simpa [mag,scalar] using hj : 0<mag (-j)) hj q a v hp ha)

end MWZ.BDOrderA.Native
