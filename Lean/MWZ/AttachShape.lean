module
public import MWZ.AttachSum
public import MWZ.WindowFamily
/-! Any nondegenerate physical triangle is realized by a hard routing.
We also check the list of external-leg assignments up to reversal of
the nonmixing legs and permutation of the identical neutral legs. -/
open Complex Clock Clock.Bulk
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window MWZ.External

def cyclic : Places := [[0,1,2,3],[1,2,0,3],[2,0,1,3]]
def sortPair (p : List ℕ) := [min (p.getD 0 0) (p.getD 1 1),max (p.getD 0 0) (p.getD 1 1),
  p.getD 2 2,p.getD 3 3]
def inventory : Prop :=
  Window.single.length=112 ∧ Window.single.Nodup ∧
  (cyclic.map sortPair).Perm singleBE ∧ (cyclic.flatMap routesC).Perm (singleC.flatMap routesC)
theorem counts : inventory := by
  exact ⟨Window.sizes.2.1,Window.distinct.2.1,by decide +kernel,by decide +kernel⟩

lemma closed {K : Mom} {r t u : ℝ} (hr : 0<r) (ht : 0<t) (hu : 0<u)
    (R : mag (K 2) = r) (T : mag (K 0) = t) (U : mag (K 1) = u)
    (hz : K 0+K 1+K 2=0) : Triplet K r t u := by
  have n (i : Vec) : mag (-i) = mag i := by simp [mag,scalar]
  have a : K 0+K 1= -K 2 := eq_neg_of_add_eq_zero_left hz
  have b : K 1+K 2= -K 0 := eq_neg_of_add_eq_zero_left (by rw [← hz]; abel)
  have e : K 2+K 0= -K 1 := eq_neg_of_add_eq_zero_left (by rw [← hz]; abel)
  exact ⟨⟨R,T,U,by rw [a,n,R],hr,ht,hu⟩,
    ⟨T,U,R,show mag (K 1+K 2)=t by rw [b,n,T],ht,hu,hr⟩,
    ⟨U,R,T,show mag (K 2+K 0)=u by rw [e,n,U],hu,hr,ht⟩⟩

theorem realize {r t u : ℝ} (hr : 0<r) (ht : 0<t) (hu : 0<u)
    (hs : r+t+u=1) (ar : 2*r<1) (at' : 2*t<1) (au : 2*u<1) :
    ∃ K : Mom, Triplet K r t u ∧ K 0+K 1+K 2=0 := by
  let x := (r^2-t^2-u^2)/(2*t)
  have xx : x* (2*t)=r^2-t^2-u^2 := div_mul_cancel₀ _ (by positivity)
  have low : -u < x := by
    apply (mul_lt_mul_iff_left₀ (show 0<2*t by positivity)).mp
    rw [xx]
    nlinarith [mul_pos (show 0<r+t-u by linarith) (show 0<r+u-t by linarith)]
  have high : x < u := by
    apply (mul_lt_mul_iff_left₀ (show 0<2*t by positivity)).mp
    rw [xx]
    nlinarith [mul_pos (show 0<t+u-r by linarith) (show 0<t+u+r by positivity)]
  let y := Real.sqrt (u^2-x^2)
  have yy : y^2=u^2-x^2 := Real.sq_sqrt (by nlinarith [mul_pos (sub_pos.mpr high) (show 0<u+x by linarith)])
  let a := Triad.ray t
  let b : Vec := ![x,y,0]
  let K : Mom := fun i => if i=0 then a else if i=1 then b else -(a+b)
  have hu' : mag b = u := by
    have q : scalar b b = u^2 := by simp [b,scalar,Fin.sum_univ_succ];nlinarith
    rw [mag,q,Real.sqrt_sq hu.le]
  have hr' : mag (-(a+b)) = r := by
    have q : scalar (-(a+b)) (-(a+b))=r^2 := by
      simp [a,b,Triad.ray,scalar,Fin.sum_univ_succ];nlinarith
    rw [mag,q,Real.sqrt_sq hr.le]
  have z : K 0+K 1+K 2=0 := add_neg_cancel (a+b)
  exact ⟨K,closed hr ht hu hr' (Triad.radial ht) hu' z,z⟩

def reversals (p : Model) (B₀ : ℂ) : Prop :=
  ∀ (K : Mom) (_ : 0<mag (K 3)) (q : Bool) (w : Cutoffs),
  (∀ a t, conj (rawD p B₀ K q a t w) = rawD p B₀ K (!q) (flip a) t w) ∧
  (0<mag (K 0+K 1) → ∀ z a t, conj (rawB p B₀ K q z a t w) = rawB p B₀ K (!q) z (flip a) t w) ∧
  (0<mag (K 2) → ∀ s d a t, conj (rawE p B₀ K q s d a t w) = rawE p B₀ K (!q) s d (flip a) t w) ∧
  (0<mag (K 0+K 1) → 0<mag (K 1) → 0<mag (K 0+K 3) →
    ∀ d a t, conj (rawC p B₀ K q d a t w) = rawC p B₀ K (!q) d (flip a) t w)

theorem charges {p : Model} {g : Action.Grad} {pot f v : Wave} (h : EOM p g pot f v) :
    reversals p (f 0) := fun _ hs q w =>
  ⟨fun a t => reverseD h hs q a t w,fun hk z a t => reverseB h hs q hk z a t w,
    fun hk s d a t => reverseE h hs q hk s d a t w,
    fun hk hj hu d a t => reverseC h hs q hk hj hu d a t w⟩
end MWZ.Attach
