module
public import MWZ.PhaseGeometry
open Filter Set Clock
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Probe.Geometry
open MWZ.Window MWZ.Link
variable {k u s : ℝ} (hk : 0 < k) (hu : 0 < u)
include hk hu

lemma hard (hs : s ∈ Icc 0 (min k u)) : Crossed (quad k u s) := by
  obtain ⟨a,b,c,d⟩ := lengths hk hu hs
  constructor
  · intro i hi
    interval_cases i <;> simp [quad,mom,a,b,c,d,hk,hu]
  · intro i j hi hj neq
    interval_cases i <;> interval_cases j <;> first
      | exact (neq (by decide)).elim
      | exact mix hk hu hs _ _ (by norm_num) (by norm_num)
      | rw [add_comm]; exact mix hk hu hs _ _ (by norm_num) (by norm_num)

lemma legs (hs : s ∈ Ioc 0 (min k u)) : ∃ Y : MWZ.Late.Legs, quad k u s = momenta Y := by
  let a := left k s 1
  let b := left k s (-1)
  let c := right u s 1
  let d := right u s (-1)
  have z : a+b+c+d=0 := total _ _ _
  have h := hard hk hu ⟨hs.1.le,hs.2⟩
  have a₀ : 0 < mag a := h.1 0 (by decide)
  have a₁ : 0 < mag b := h.1 1 (by decide)
  have a₂ : 0 < mag c := h.1 2 (by decide)
  have a₃ : 0 < mag d := h.1 3 (by decide)
  have t (x y v r : Vec) (e : x+y+v+r=0) (p : 0<mag r) : 0<mag (x+y+v) := by
    rw [eq_neg_of_add_eq_zero_left e,mag_flip]
    exact p
  refine ⟨⟨a,b,c,d,z,?_⟩,rfl⟩
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a₀
  · exact a₁
  · exact a₂
  · exact a₃
  · exact hs.1.trans_eq (pair k u hs.1).1.symm
  · exact h.2 0 2 (by decide) (by decide) (by decide)
  · exact h.2 0 3 (by decide) (by decide) (by decide)
  · exact h.2 1 2 (by decide) (by decide) (by decide)
  · exact h.2 1 3 (by decide) (by decide) (by decide)
  · exact hs.1.trans_eq (pair k u hs.1).2.symm
  · exact t _ _ _ _ z a₃
  · exact t _ _ _ _ ((by abel : a+b+d+c=a+b+c+d).trans z) a₂
  · exact t _ _ _ _ ((by abel : a+c+d+b=a+b+c+d).trans z) a₁
  · exact t _ _ _ _ ((by abel : b+c+d+a=a+b+c+d).trans z) a₀

theorem realizable :
    ∃ Y, Family Y (quad k u) (min k u) (min k u) (max k u) := by
  have m := lt_min hk hu
  have ex : ∀ t : ℝ, ∃ Y : MWZ.Late.Legs, t ∈ Ioc 0 (min k u) → quad k u t = momenta Y := by
    intro t
    by_cases ht : t ∈ Ioc 0 (min k u)
    · obtain ⟨y,hy⟩ := legs hk hu ht
      exact ⟨y,fun _ => hy⟩
    obtain ⟨y,_⟩ := legs hk hu (right_mem_Ioc.mpr m)
    exact ⟨y,fun h => (ht h).elim⟩
  choose Y h using ex
  obtain ⟨a,b,c,d⟩ := lengths hk hu (left_mem_Icc.mpr m.le)
  refine ⟨Y,m,m,hk.trans_le (le_max_left _ _),⟨?_,?_⟩,fun _ t => hard hk hu t,?_,
    ⟨a.trans b.symm,c.trans d.symm⟩,?_,fun t ht => ⟨h t ht,(pair k u ht.1).1⟩⟩
  · intro i
    apply Continuous.continuousOn
    apply continuous_pi
    intro j
    rcases i with _|_|_|i <;> fin_cases j <;>
      simp [quad,mom,left,right,transverse] <;> fun_prop
  · intro i t ht
    obtain ⟨e,f,g,j⟩ := lengths hk hu ht
    rcases i with _|_|_|i <;> simp [quad,mom,a,b,c,d,e,f,g,j]
  · intro i hi
    interval_cases i <;> simp [Window.Late.Band,quad,mom,a,b,c,d]
  · simp only [quad,mom,(duo k u 0).1,(duo k u 0).2]
    constructor <;> ext i <;> fin_cases i <;> simp
end MWZ.Probe.Geometry
