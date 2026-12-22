module
public import MWZ.GeneralDyson
public import MWZ.GeneralDiffEnds
public import MWZ.GeneralSew

/-! Kinematics for the collapsed limit. Prescribe only the conserved
diagonal and limiting hard energy sums. No limit of any unit vector,
angle or individual hard leg is included in the hypotheses. -/
open Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window MWZ.Spectrum

structure Path (k l : ℝ) (X : ℝ → Mom) : Prop where
  physical : ∀ᶠ s in pos0, X s 0 + X s 1 + (X s 2 + X s 3) = 0 ∧ mag (X s 0 + X s 1) = s
  left : Tendsto (fun s => mag (X s 0) + mag (X s 1)) pos0 (𝓝 (k+k))
  right : Tendsto (fun s => mag (X s 2) + mag (X s 3)) pos0 (𝓝 (l+l))

variable {k l : ℝ} {X : ℝ → Mom}

theorem Path.soft (h : Path k l X) :
    Tendsto (fun s => mag (X s 0 + X s 1)) pos0 (𝓝 0) ∧
    Tendsto (fun s => mag (X s 2 + X s 3)) pos0 (𝓝 0) := by
  have t : Tendsto (fun s => s) pos0 (𝓝 (0:ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨t.congr' (h.physical.mono fun _ e => e.2.symm),t.congr' ?_⟩
  filter_upwards [h.physical] with s a
  exact a.2.symm.trans (by rw [eq_neg_of_add_eq_zero_left a.1,mag_flip])

private theorem pair {a b : ℝ → Vec}
    (hs : Tendsto (fun s => mag (a s + b s)) pos0 (𝓝 0))
    (ht : Tendsto (fun s => mag (a s) + mag (b s)) pos0 (𝓝 (k+k))) :
    Tendsto (fun s => mag (a s)) pos0 (𝓝 k) ∧
    Tendsto (fun s => mag (b s)) pos0 (𝓝 k) := by
  have g : Tendsto (fun s => mag (a s) - mag (b s)) pos0 (𝓝 0) := by
    apply squeeze_zero_norm' _ hs
    exact .of_forall fun s => by rw [Real.norm_eq_abs]; exact soft_gap _ _
  have u := (ht.add g).div_const 2
  have v := (ht.sub g).div_const 2
  rw [show (k+k+0)/2 = k by ring] at u
  rw [show (k+k-0)/2 = k by ring] at v
  constructor
  · apply u.congr'
    exact .of_forall fun _ => by ring
  · apply v.congr'
    exact .of_forall fun _ => by ring

theorem Path.arms (h : Path k l X) :
    Tendsto (fun s => mag (X s 0)) pos0 (𝓝 k) ∧
    Tendsto (fun s => mag (X s 1)) pos0 (𝓝 k) ∧
    Tendsto (fun s => mag (X s 2)) pos0 (𝓝 l) ∧
    Tendsto (fun s => mag (X s 3)) pos0 (𝓝 l) := by
  obtain ⟨a,b⟩ := pair (a := fun s => X s 0) (b := fun s => X s 1) h.soft.1 h.left
  exact ⟨a,b,pair (a := fun s => X s 2) (b := fun s => X s 3) h.soft.2 h.right⟩

theorem Path.band (h : Path k l X) (hk : 0<k) (hl : 0<l) :
    ∃ d D : ℝ, 0<d ∧ 0<D ∧ ∀ᶠ s in pos0, GeneralDiff.Config d D (X s) := by
  let d := min k l / 2
  let D := max k l + 1
  have hd : 0 < d := by unfold d; positivity
  have hD : 0 < D := by unfold D; positivity
  have a : Ioo d D ∈ 𝓝 k := Ioo_mem_nhds
    (by unfold d; linarith [min_le_left k l]) (by unfold D; linarith [le_max_left k l])
  have b : Ioo d D ∈ 𝓝 l := Ioo_mem_nhds
    (by unfold d; linarith [min_le_right k l]) (by unfold D; linarith [le_max_right k l])
  obtain ⟨t,u,v,w⟩ := h.arms
  refine ⟨d,D,hd,hD,?_⟩
  filter_upwards [t a,u a,v b,w b,h.physical,h.soft.1.eventually (gt_mem_nhds
    (show (0:ℝ)<d/24 by positivity))] with s t₀ t₁ t₂ t₃ phys sm
  refine ⟨?_,phys.1,sm⟩
  intro i hi
  interval_cases i
  · exact ⟨(mem_Ioo.mp t₀).1.le,(mem_Ioo.mp t₀).2.le⟩
  · exact ⟨(mem_Ioo.mp t₁).1.le,(mem_Ioo.mp t₁).2.le⟩
  · exact ⟨(mem_Ioo.mp t₂).1.le,(mem_Ioo.mp t₂).2.le⟩
  · exact ⟨(mem_Ioo.mp t₃).1.le,(mem_Ioo.mp t₃).2.le⟩

end MWZ.General
