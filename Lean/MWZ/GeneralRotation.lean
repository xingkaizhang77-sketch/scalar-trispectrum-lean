module
public import MWZ.GeneralBridge

/-! A pointwise choice of axes for the external single-soft limit.
Householder reflection sends the soft vector to the reference ray.
No convergence of directions or of the family of maps is required. -/
open Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window MWZ.Spectrum MWZ.Triad

private theorem dot_symm (u v : Vec) : scalar u v = scalar v u := by
  unfold scalar
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem dot_sub (u v w : Vec) :
    scalar u (v-w) = scalar u v - scalar u w := by
  simp only [scalar,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

private theorem dot_smul (u v : Vec) (a : ℝ) : scalar u (a • v) = a * scalar u v := by
  simp only [scalar,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def house (v : Vec) : Vec →ₗ[ℝ] Vec where
  toFun u := u - (2 * scalar v u / scalar v v) • v
  map_add' u w := by
    have a : scalar v (u+w) = scalar v u + scalar v w := by
      simp only [scalar,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    rw [a,mul_add,add_div,add_smul]
    abel
  map_smul' a u := by
    simp only [RingHom.id_apply,dot_smul,smul_sub,smul_smul]
    rw [show 2 * (a * scalar v u) / scalar v v = a * (2 * scalar v u / scalar v v) by ring]

private lemma house_eq (v u : Vec) : house v u = u - (2 * scalar v u / scalar v v) • v := rfl

lemma twice (v : Vec) : Function.Involutive (house v) := by
  intro u
  by_cases z : scalar v v = 0
  · simp [house_eq,z]
  rw [house_eq,house_eq,dot_sub,dot_smul,div_mul_cancel₀ _ z]
  rw [show 2 * (scalar v u - 2 * scalar v u) / scalar v v =
    -(2 * scalar v u / scalar v v) by ring,neg_smul]
  abel

/-- Orthogonal linear equivalence with the identity convention when
the soft vector already points along the reference ray. -/
def turn (q : ℝ) (v : Vec) : Vec ≃ₗ[ℝ] Vec :=
  LinearEquiv.ofInvolutive (house (v - ray q)) (twice _)

theorem turn_dot (q : ℝ) (v u w : Vec) :
    scalar (turn q v u) (turn q v w) = scalar u w := by
  let a := v - ray q
  change scalar (house a u) (house a w) = scalar u w
  by_cases z : scalar a a = 0
  · simp [house_eq,z]
  rw [house_eq,house_eq,dot_sub,dot_smul,dot_symm _ w,dot_sub,dot_smul,
    dot_symm (u - _ • a) a,dot_sub a u,dot_smul,dot_symm w u,dot_symm w a]
  field_simp
  ring

theorem turn_mag (q : ℝ) (v u : Vec) : mag (turn q v u) = mag u := by
  simp only [mag,turn_dot]

theorem turn_ray {q : ℝ} {v : Vec} (hq : 0<q) (hv : mag v=q) :
    turn q v v = ray q := by
  change house (v-ray q) v = ray q
  by_cases z : v=ray q
  · subst v
    simp [house_eq]
  have nz : scalar (v-ray q) (v-ray q) ≠ 0 := by
    intro h
    apply z
    apply sub_eq_zero.mp
    apply funext
    intro i
    have w := (Finset.sum_eq_zero_iff_of_nonneg
      (f:=fun j => (v-ray q) j * (v-ray q) j)
      (fun _ _ => mul_self_nonneg _)).mp h i (Finset.mem_univ _)
    exact mul_self_eq_zero.mp w
  have e : 2 * scalar (v-ray q) v = scalar (v-ray q) (v-ray q) := by
    rw [dot_sub,dot_symm _ v,dot_sub,dot_symm (v-ray q) (ray q),dot_sub,dot_symm (ray q) v,
      ← mag_square,← mag_square,hv,Triad.radial hq]
    ring
  rw [house_eq,e,div_self nz,one_smul,sub_sub_cancel]

def align (X : ℝ → Mom) (s : ℝ → Vec) : ℝ → Mom := fun q a => turn q (s q) (X q a)

structure Rotated (X : ℝ → Mom) (s : ℝ → Vec) (Y : ℝ → Mom) (x y z : ℝ) : Prop where
  axes : ∀ q a, Y q a = turn q (s q) (X q a)
  ray_eq : ∀ q, 0<q → turn q (s q) (s q) = ray q
  close : ∀ᶠ q in pos0, Y q 0 + Y q 1 + Y q 2 + ray q = 0
  first : Tendsto (fun q => mag (Y q 0)) pos0 (𝓝 x)
  second : Tendsto (fun q => mag (Y q 1)) pos0 (𝓝 y)
  third : Tendsto (fun q => mag (Y q 2)) pos0 (𝓝 z)
  dot : ∀ q a b, scalar (Y q a) (Y q b) = scalar (X q a) (X q b)
  length : ∀ q a, mag (Y q a) = mag (X q a)
  pair : ∀ q a b, mag (Y q a + Y q b) = mag (X q a + X q b)
  soft_dot : ∀ q, 0<q → ∀ a, scalar (Y q a) (ray q) = scalar (X q a) (s q)
  soft_pair : ∀ q, 0<q → ∀ a, mag (Y q a + ray q) = mag (X q a + s q)

theorem rotation {X : ℝ → Mom} {s : ℝ → Vec} {x y z : ℝ}
    (radial : ∀ q, 0<q → mag (s q) = q)
    (close : ∀ᶠ q in pos0, X q 0 + X q 1 + X q 2 + s q = 0)
    (h₀ : Tendsto (fun q => mag (X q 0)) pos0 (𝓝 x))
    (h₁ : Tendsto (fun q => mag (X q 1)) pos0 (𝓝 y))
    (h₂ : Tendsto (fun q => mag (X q 2)) pos0 (𝓝 z)) :
    Rotated X s (align X s) x y z := by
  have a (q : ℝ) (h : 0<q) := turn_ray h (radial q h)
  refine ⟨fun _ _ => rfl,a,?_,?_,?_,?_,fun _ _ _ => turn_dot ..,fun _ _ => turn_mag ..,
    ?_,?_,?_⟩
  · filter_upwards [close,self_mem_nhdsWithin] with q e h
    simpa only [align,map_add,map_zero,a q h] using congrArg (turn q (s q)) e
  · simpa only [align,turn_mag] using h₀
  · simpa only [align,turn_mag] using h₁
  · simpa only [align,turn_mag] using h₂
  · intro q i j
    simp only [align,← map_add,turn_mag]
  · intro q h i
    simpa only [align,a q h] using turn_dot q (s q) (X q i) (s q)
  · intro q h i
    simpa only [align,map_add,a q h] using turn_mag q (s q) (X q i + s q)

end MWZ.General

namespace MWZ.General
open MWZ.Window MWZ.Spectrum MWZ.Triad

/-- Insert the actual soft vector before choosing an axis. -/
def withSoft (K : Mom) (v : Vec) : Mom := fun n => if n = 3 then v else K n

namespace Rotated
variable {X Y : ℝ → Mom} {s : ℝ → Vec} {x y z : ℝ} (h : Rotated X s Y x y z)
  {q : ℝ} (hq : 0<q)
include h hq

lemma route (n : ℕ) : Attach.route (Y q) q n = turn q (s q) (withSoft (X q) (s q) n) := by
  by_cases c : n=3
  · simp [Attach.route,withSoft,c,h.ray_eq q hq]
  · simp [Attach.route,withSoft,c,h.axes]

lemma cut (I : Selection.Labels) :
    Selection.vector I (Attach.route (Y q) q) =
      turn q (s q) (Selection.vector I (withSoft (X q) (s q))) := by
  induction I with
  | nil => simp [Selection.vector]
  | cons n I ih =>
    simp only [Selection.vector,List.map_cons,List.sum_cons] at *
    rw [map_add,ih,h.route hq n]

lemma cut_mag (I : Selection.Labels) :
    mag (Selection.vector I (Attach.route (Y q) q)) =
      mag (Selection.vector I (withSoft (X q) (s q))) := by
  rw [h.cut hq I,turn_mag]

lemma cut_dot (I J : Selection.Labels) :
    scalar (Selection.vector I (Attach.route (Y q) q))
      (Selection.vector J (Attach.route (Y q) q)) =
    scalar (Selection.vector I (withSoft (X q) (s q)))
      (Selection.vector J (withSoft (X q) (s q))) := by
  rw [h.cut hq I,h.cut hq J,turn_dot]

/-- Compare each heavy line in the actual Wick kernels, including
the two different routings of the four-vertex graph. -/
lemma wire (i : Item) (G) (g : G ∈ (i.job 0).L.target) (u : useGraph (i.job 0).both G = true)
    (r a b) (l : Bond.link r a b ∈ G) :
    Option.map mag ((i.job (Attach.route (Y q) q)).s.internal r) =
      Option.map mag ((i.job (withSoft (X q) (s q))).s.internal r) := by
  rw [(Selection.wire i _ G g u r a b l).2,(Selection.wire i _ G g u r a b l).2]
  simp only [Option.map_some,h.cut_mag hq]

end Rotated
end MWZ.General
