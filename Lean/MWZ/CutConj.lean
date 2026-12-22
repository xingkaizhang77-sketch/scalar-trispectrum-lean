module
public import MWZ.CutFinite
open Complex MeasureTheory Filter Set Clock Clock.InIn Clock.Bulk
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Ray
open MWZ.Window.Split MWZ.FiniteCollapsed
variable (P : MWZ.Window.Model) {k r : ℝ} (e : ℝ)

def reflected (E : End) : End := ⟨-E.w,conj E.u,conj E.v⟩

lemma ray_conj {j : ℂ} (hj : branch j) {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (slope (conj j) e*x)^conj z = conj ((slope j e*x)^z) := by
  have h : 0 < (slope (conj j) e*x).re := by
    rcases hj with rfl|rfl <;> simp [slope,hx]
  rw [cpow_conj _ _ (slitPlane_arg_ne_pi (mem_slitPlane_iff.mpr (.inl h)))]
  simp [slope]

lemma raw_reflected (E : End) {j : ℂ} (hj : branch j) (hr : 0 < r) (hs : r < 1) :
    raw (reflected E) (conj j) e r = conj (raw E j e r) := by
  have f : s (reflected E).w = conj (s E.w) := by simp [reflected,s,ix,map_ofNat]
  rw [raw,raw,map_add,← intervalIntegral.intervalIntegral_conj]
  congr 1
  · apply intervalIntegral.integral_congr
    intro x hx
    have h := ray_conj e hj (pos hr hs hx) (s E.w-1)
    rw [map_sub,map_one] at h
    simp only [Ray.density,f,h]
    simp [reflected,slope,← exp_conj,map_ofNat]
  · rw [f,ray_conj e hj hr]
    simp [reflected]

def branchRead (ks k e r : ℝ) (q : Bool) : Data :=
  weighted ks P.m fun a v =>
    let E := endpoint P q v
    I * MWZ.sign a * extNorm k ^ 2 * (2*(k:ℂ))^(-s E.w) * raw E (I*MWZ.sign a) e r

lemma mirror (ks : ℝ) (hk : 0 < k) (hr : 0 < r) (hs : r < 1) (q : Bool) :
    branchRead P ks k e r q = dataAt P e r ks k q := by
  cases q
  case true => rfl
  funext b a
  have hb : branch (I*MWZ.sign (!a)) := by cases a <;> simp [branch,MWZ.sign]
  have h : I*MWZ.sign a = conj (I*MWZ.sign (!a)) := by cases a <;> simp [MWZ.sign]
  have w : (2*(k:ℂ)).arg ≠ Real.pi :=
    slitPlane_arg_ne_pi (mem_slitPlane_iff.mpr (.inl (by simp [hk])))
  have g (u : Bool) :
      let E := endpoint P true (index P.m u)
      let D := endpoint P false (index P.m (!u))
      amp ks P.m b (!u)*(I*MWZ.sign a * extNorm k ^ 2 * (2*(k:ℂ))^(-s D.w) *
        raw D (I*MWZ.sign a) e r) =
      conj (amp ks P.m (!b) u*(I*MWZ.sign (!a)*extNorm k ^ 2 * (2*(k:ℂ))^(-s E.w) *
        raw E (I*MWZ.sign (!a)) e r)) := by
    have d : index P.m (!u) = -index P.m u := by cases u <;> simp [index]
    have t : amp ks P.m b (!u) = conj (amp ks P.m (!b) u) := by cases b <;> simp [amp]
    have v (z : ℝ) : -s (-z) = conj (-s z) := by simp [s,ix,map_ofNat]
    dsimp only
    rw [d,reverse_end,h,t]
    change _ * (_ * _ * _ ^ (-s (-_)) * raw (reflected _) _ _ _) = _
    rw [raw_reflected e _ hb hr hs,v,cpow_conj _ _ w]
    simp [extNorm,map_ofNat]
  have f := g false
  have t := g true
  simp only [branchRead,weighted,Fintype.sum_bool,turn,dataAt,physicalData,Bool.false_eq_true,
    ite_false,map_add,Bool.not_true,Bool.not_false] at f t ⊢
  exact (congrArg₂ (· + ·) f t).trans (add_comm _ _)
end MWZ.Ray
