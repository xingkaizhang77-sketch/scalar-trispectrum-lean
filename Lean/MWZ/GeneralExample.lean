module
public import MWZ.GeneralPath

/-! A regression family at equal limiting hard energies. The longitudinal
pieces are asymmetric, the transverse projections are not orthogonal,
and neither hard pair has equal magnitude at positive soft momentum. -/
open Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.General.Example
open MWZ.Window MWZ.Spectrum

def X (s : ℝ) : Mom :=
  Link.mom ![3/5,0,4/5] ![-3/5,0,s-4/5] ![3/7,6/7,2/7] ![-3/7,-6/7,-s-2/7]

lemma pairs (s : ℝ) :
    X s 0 + X s 1 = ![0,0,s] ∧ X s 2 + X s 3 = ![0,0,-s] := by
  constructor <;> ext i <;> fin_cases i <;> simp [X,Link.mom] <;> ring

lemma lengths (s : ℝ) :
    mag (X s 0) = 1 ∧ mag (X s 1) = Real.sqrt (1-8*s/5+s^2) ∧
    mag (X s 2) = 1 ∧ mag (X s 3) = Real.sqrt (1+4*s/7+s^2) := by
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num [mag,scalar,X,Link.mom,Fin.sum_univ_succ] <;>
    congr 1 <;> ring

theorem path : Path 1 1 X := by
  have t : Tendsto (fun s => s) pos0 (𝓝 (0:ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  constructor
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [(pairs s).1,(pairs s).2]
    constructor
    · ext j
      fin_cases j <;> simp
    · simp [mag,scalar,Fin.sum_univ_succ,← sq,Real.sqrt_sq (mem_Ioi.mp hs).le]
  · have u := ((t.const_mul 8).div_const 5)
    have v := (((u.const_sub 1).add (t.pow 2)).sqrt).const_add 1
    norm_num at v ⊢
    exact v.congr' (.of_forall fun s => by simp only [(lengths s).1,(lengths s).2.1])
  · have u := ((t.const_mul 4).div_const 7)
    have v := (((u.const_add 1).add (t.pow 2)).sqrt).const_add 1
    norm_num at v ⊢
    exact v.congr' (.of_forall fun s => by simp only [(lengths s).2.2.1,(lengths s).2.2.2])

def transverse (v : Vec) : Vec := ![v 0,v 1,0]

theorem asymmetric {s : ℝ} (hs : 0<s) (small : s<1) :
    mag (X s 1) < mag (X s 0) ∧ mag (X s 2) < mag (X s 3) ∧
    scalar (transverse (X s 0)) (transverse (X s 2)) = 9/35 := by
  obtain ⟨a,b,c,d⟩ := lengths s
  rw [a,b,c,d]
  refine ⟨?_,?_,?_⟩
  · exact (Real.sqrt_lt' one_pos).2 (by nlinarith)
  · exact (Real.lt_sqrt zero_le_one).2 (by nlinarith)
  · norm_num [scalar,transverse,X,Link.mom,Fin.sum_univ_succ]

/-- Instantiate both ends of the proof with the same asymmetric path. -/
theorem regression {p : Model} {g : Action.Grad} {pot f v : Wave} (h : EOM p g pot f v) :
    (∀ᶠ s in pos0, ∀ w, GeneralDyson.Readout w p (f 0) (X s) s) ∧
    Tendsto (fun s => GeneralDiff.value p (X s) s) pos0 (𝓝 0) := by
  obtain ⟨d,D,hd,hD,c⟩ := path.band one_pos one_pos
  refine ⟨?_,(GeneralDiff.ready p hd hD _ c).2⟩
  filter_upwards [c,path.physical,self_mem_nhdsWithin] with s cfg x hs
  exact fun w => GeneralDyson.read w h hd cfg hs x.2

end MWZ.General.Example
