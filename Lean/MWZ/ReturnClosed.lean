module
public import MWZ.SwitchingBD
/-! A late finite part, affine in finitely many lower primitives, passes to the limit of these primitives without any uniform estimate on the subtracted integrand. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}


section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {T : Type} (L : Filter T) (A : T → V →ₗ[ℂ] ℂ)

def graph : Submodule ℂ (V × ℂ) where
  carrier := {z | Tendsto (fun t => A t z.1) L (𝓝 z.2)}
  zero_mem' := by simp only [mem_ofPred, Prod.fst_zero,Prod.snd_zero,map_zero]; exact tendsto_const_nhds
  add_mem' := by
    intro a b ha hb
    simp only [mem_ofPred,Prod.fst_add,Prod.snd_add,map_add] at *
    exact ha.add hb
  smul_mem' := by
    intro a b hb
    simp only [mem_ofPred,Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul] at *
    exact hb.const_mul a

theorem exchange {I : Type} {l : Filter I} [l.NeBot] (offset : T → ℂ)
    {P : I → V} {q : I → ℂ} {p : V} {z : ℂ} (hp : Tendsto P l (𝓝 p))
    (hq : Tendsto q l (𝓝 z))
    (hw : ∀ᶠ i in l, Tendsto (fun t => offset t + A t (P i)) L (𝓝 (q i))) :
    Tendsto (fun t => offset t + A t p) L (𝓝 z) := by
  obtain ⟨i,hi⟩ := hw.exists
  have r := (hp.sub_const (P i)).prodMk_nhds (hq.sub_const (q i))
  have h : (p - P i,z - q i) ∈ graph L A := by
    apply (graph L A).isClosed_of_finiteDimensional.mem_of_tendsto r
    filter_upwards [hw] with k hk
    change Tendsto (fun t => A t (P k - P i)) L (𝓝 (q k - q i))
    simpa only [map_sub,add_sub_add_left_eq_sub] using hk.sub hi
  change Tendsto (fun t => A t (p - P i)) L (𝓝 (z - q i)) at h
  simpa only [map_sub,add_sub_cancel,add_assoc] using (hi.add h)
end
end MWZ.Return
