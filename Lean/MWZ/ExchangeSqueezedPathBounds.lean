module
public import MWZ.ExchangeSqueezedPathGeometry

/-! The hard weight for every direct and mixed Wick placement converges
and has a single polynomial envelope on the entire regulated past. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.External MWZ.Spectrum
open MWZ.FiniteCollapsed MWZ.ExchangeBox MWZ.Triad MWZ.Span
open MWZ.Window.Late (Band all_legs all_unit legCost)

variable {n : ℕ} {i j s : ℝ → Vec} {R : ℝ} {u v : Vec}

lemma leg_major (c : Tendsto (fun k => mag (i k)) pos0 (𝓝 R)) (hR : 0<R)
    (a : Signs n) (l : Fin n) (y : Bool) :
    Major (fun t k => Window.external (i k) y (a l) (t l)) := by
  obtain ⟨A,ha,U⟩ := all_unit true
  obtain ⟨B,hb,V⟩ := all_unit false
  let d := R/2
  let D := R+R
  have hd : 0<d := half_pos hR
  have hD : 0<D := add_pos hR hR
  refine ⟨legCost d D A B 1,2,(all_legs ha U hb V one_pos hd hD).pos,?_⟩
  have b : ∀ᶠ k in pos0, Band d D (i k) :=
    c.eventually (Icc_mem_nhds (half_lt_self hR) (lt_add_of_pos_right _ hR))
  filter_upwards [b] with k hk
  refine ⟨fun _ => Window.light_reg a l y _,?_⟩
  intro t m hm ht
  apply ((all_legs ha U hb V (pos t) hd hD).size _ hk _ (inside hm ht l) y (a l)).trans
  let C := 1/(2*d^3)
  have hc : 0 < C := by unfold C;positivity
  have e := big t
  have x : rad t ≤ rad t ^ 2 := by nlinarith
  unfold legCost
  change 2*(C*(A+B)*D^2*rad t^2)+D^2*rad t*C+C ≤ _
  calc _ ≤ 2*(C*(A+B)*D^2*rad t^2)+D^2*rad t^2*C+C*rad t^2 := by
             have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x
               (sq_nonneg D)) hc.le
             exact add_le_add (add_le_add le_rfl m) (le_mul_of_one_le_right hc.le (e.trans x))
       _ = _ := by unfold C;ring

lemma prop_major (p : Model) (c : Tendsto (fun k => mag (j k)) pos0 (𝓝 R))
    (hR : 0<R) (a : Signs 2) : Major (fun t k => Window.prop p (j k) a t 0 1) := by
  obtain ⟨C,hC,H⟩ := ExchangeBox.massive p a 0 1
  refine ⟨C,3,hC,?_⟩
  filter_upwards [c.eventually (lt_mem_nhds hR)] with k hk
  exact ⟨fun _ => hard_reg p a 0 1 hk,H _ hk⟩

lemma ins_major (p : Model) (a : Signs n) (l : Fin n) (w : Source) :
    Major (fun t _ => ins p w (a l) (t l)) :=
  fixed (fun _ => insertion_reg p a l w) (inserted p w (a l) l)

lemma scalar_major {X : ℝ → ℂ} {z : ℂ} (h : Tendsto X pos0 (𝓝 z)) :
    Major (fun (_ : Times n) k => X k) := by
  refine ⟨‖z‖+1,0,by positivity,?_⟩
  filter_upwards [h.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))] with k hk
  exact ⟨fun _ => continuousOn_const,fun _ _ _ _ => by
    rw [pow_zero,mul_one]
    exact (show ‖X k‖ < ‖z‖+1 from hk).le⟩

def angularWeight (z : Option Bool) (u v : Vec) : ℂ :=
  if z = some true then scalar u v else 1

def angularSource (z : Option Bool) : Source :=
  .charged true (if z.isSome then some false else none) 0 0

lemma separateAngle (p : Model) (a : Bool) (z : Option Bool) (u v : Vec) (t : ℝ) :
    ins p (.charged true z u v) a t =
      ins p (angularSource z) a t * angularWeight z u v := by
  rcases z with _|(_|_) <;>
    simp [ins,angularSource,angularWeight,Window.factor,fac]
  ring

structure Stable (G : ℝ → Weight n) (G₀ : Weight n) : Prop where
  major : ∀ a, Major (fun t k => G k a t)
  point : ∀ a t, Tilt.neg t → Tendsto (fun k => G k a t) pos0 (𝓝 (G₀ a t))

variable (p : Model) (hR : 0<R) (c : Moving R i j s) (hu : mag u = R) (hv : mag v = R)
include hR c hu hv

lemma direct_stable (hz : u+v=0) (z : Option Bool) :
    Stable (fun k => Split.direct p (i k) (j k) true z) (Split.direct p u v true z) := by
  have w : Tendsto (fun k => angularWeight z (i k) (j k)) pos0 (𝓝 (angularWeight z u v)) := by
    unfold angularWeight
    split_ifs
    · exact c.dot hu hv hz
    · exact tendsto_const_nhds
  constructor
  · intro a
    have b : Major (fun (_ : Times 1) _ => (2:ℂ)) :=
      fixed (fun _ => continuousOn_const) (Uniform.const 2)
    simp only [Split.direct,separateAngle]
    exact ((b.mul ((ins_major p a 0 (angularSource z)).mul (scalar_major w))).mul
      (leg_major c.scale hR a 0 (timeFlag z))).mul (leg_major c.swap.scale hR a 0 (timeFlag z))
  · intro a t _
    have d := light_limit (hR.trans_eq hu.symm) (hu.symm ▸ c.scale) (timeFlag z) (a 0) (t 0)
    have e := light_limit (hR.trans_eq hv.symm) (hv.symm ▸ c.swap.scale) (timeFlag z) (a 0) (t 0)
    simp only [Split.direct,separateAngle]
    exact (((w.const_mul _).const_mul (2:ℂ)).mul d).mul e

lemma mixed_stable (y : Bool) :
    Stable (fun k => Split.mixed p (i k) (j k) true y) (Split.mixed p u v true y) := by
  constructor
  · intro a
    exact ((((ins_major p a 0 .current).mul (ins_major p a 1 (.mixing true y))).mul
      (leg_major c.scale hR a 0 true)).mul (leg_major c.swap.scale hR a 1 y)).mul
      (prop_major p c.swap.scale hR a)
  · intro a t ht
    have d := light_limit (hR.trans_eq hu.symm) (hu.symm ▸ c.scale) true (a 0) (t 0)
    have e := light_limit (hR.trans_eq hv.symm) (hv.symm ▸ c.swap.scale) y (a 1) (t 1)
    have f := massive_limit (hR.trans_eq hv.symm) (hv.symm ▸ c.swap.scale) p a t ht
    exact ((d.const_mul _).mul e).mul f

end MWZ.ExchangeSqueezed
