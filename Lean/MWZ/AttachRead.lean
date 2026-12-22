module
public import MWZ.AttachTest
/-! Both signs of the mass index with the remaining hard times fixed. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad Clock.Bulk.SoftRetarded
variable {p : Model} {K : Mom} {g : Action.Grad} {pot f u : Wave} {P : Bool → Wave} {v : ℝ}
    (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2)
include h hp ha hv

theorem readD (K : Mom) (a : Signs 1) (t : Times 1) (ht : t 0<0) :
    Tendsto (sample v (extract p (fun k => rawD p (f 0) (Attach.route K k) true a t)
      (fun _ => HD p K true a t * initial p (a 0) (t 0)))) pos0
      (𝓝 (HD p K true a t * wave p v (t 0))) := by
  refine simple hp ha hv ht _ _ ?_
  intro k hk w
  exact reduceD h (k := Attach.route K k) (by change 0<mag (ray k);rwa [radial hk]) true a t w

theorem readB (hk : 0<mag (K 0+K 1)) (z : Option Bool) (a : Signs 2) (t : Times 2) (ht : t 1<0) :
    Tendsto (sample v (extract p (fun k => rawB p (f 0) (Attach.route K k) true z a t)
      (fun _ => HB p K true z a t * initial p (a 1) (t 1)))) pos0
      (𝓝 (HB p K true z a t * wave p v (t 1))) := by
  refine simple hp ha hv ht _ _ ?_
  intro k hj w
  exact reduceB h (k := Attach.route K k) (by change 0<mag (ray k);rwa [radial hj]) true hk z a t w

theorem readE (hk : 0<mag (K 2)) (s d : Bool) (a : Signs 2) (t : Times 2) (ht : t 0<0) :
    Tendsto (sample v (extract p (fun k => rawE p (f 0) (Attach.route K k) true s d a t)
      (fun _ => HE p K true s d a t * initial p (a 0) (t 0)))) pos0
      (𝓝 (HE p K true s d a t * wave p v (t 0))) := by
  refine simple hp ha hv ht _ _ ?_
  intro k hj w
  exact reduceE h (k := Attach.route K k) (by change 0<mag (ray k);rwa [radial hj]) true hk s d a t w

def background (p : Model) (K : Mom) (d : Bool) (a : Signs 3) (t : Times 3) (k : ℝ) :=
  leftC p K true d a t * initial p (a 1) (t 1) +
  rightC p (Attach.route K k) true d a t * initial p (a 0) (t 0)

def firstC (p : Model) (K : Mom) (d : Bool) (a : Signs 3) (t : Times 3) (v : ℝ) :=
  leftC p K true d a t * wave p v (t 1) +
  rightC p (Attach.route K 0) true d a t * wave p v (t 0)

set_option maxHeartbeats 600000 in
theorem readC (hk : 0<mag (K 0+K 1)) (hj : 0<mag (K 1)) (hi : 0<mag (K 0))
    (d : Bool) (a : Signs 3) (t : Times 3) (ht : ∀ i, t i<0) :
    Tendsto (sample v (extract p (fun k => rawC p (f 0) (Attach.route K k) true d a t)
      (background p K d a t))) pos0 (𝓝 (firstC p K d a t v)) := by
  apply identify (B := firstC p K d a t (-v))
    (show v ≠ 0 by
      have m : 0<p.m := Action.mu_pos p.principal
      intro z;rw [z] at hv;nlinarith)
  have := path_limit.neBot
  let X := leftC p K true d a t
  let Y := fun k => rightC p (Attach.route K k) true d a t
  have l := residual hp ha hv (ht 1) (tendsto_const_nhds (x := X)) (a 1)
  have r := residual hp ha hv (ht 0) (moving p hi true d a t ht) (a 0)
  have m := l.add r
  rw [add_zero] at m
  apply m.congr'
  filter_upwards [self_mem_nhdsWithin,(shifted (K 0)).eventually (lt_mem_nhds hi)] with k h₁ h₂
  have e := ((ends hp (ht 1) (mem_Ioi.mp h₁) (a 1)).const_mul X).add
    ((ends hp (ht 0) (mem_Ioi.mp h₁) (a 0)).const_mul (Y k))
  have z : Tendsto (rawC p (f 0) (Attach.route K k) true d a t) endFilter _ :=
    e.congr fun w => (reduceC h (k := Attach.route K k)
      (by change 0<mag (ray k);rwa [radial (mem_Ioi.mp h₁)]) true d hk hj h₂ a t w).symm
  rw [extract,z.limUnder_eq]
  simp only [centered,physical,initial,background,pair,firstC,X,Y,
    show endline p (a 1) (t 1) k = (fun w => lineAt w p (ray k) false (a 1) (t 1)) from rfl,
    show endline p (a 0) (t 0) k = (fun w => lineAt w p (ray k) false (a 0) (t 0)) from rfl]
  ring
end MWZ.Attach
