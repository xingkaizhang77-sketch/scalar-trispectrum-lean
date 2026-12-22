module
public import MWZ.PhaseLimit
/-! Probe the complete Dyson sum along a physical soft family. The value
at zero has no soft propagator and is used only for the hard factors. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Probe
open MWZ.Window MWZ.Link MWZ.Moving MWZ.Window.Late MWZ.Angle

def momenta (X : MWZ.Late.Legs) := mom X.p X.q X.r X.s
structure Family (Y : ℝ → MWZ.Late.Legs) (X : ℝ → Mom) (a d D : ℝ) : Prop where
  length : 0 < a
  lower : 0 < d
  upper : 0 < D
  fixed : Frozen X (Icc 0 a)
  crossed : ∀ t ∈ Icc 0 a, Crossed (X t)
  refband : HardBand d D (X 0)
  pairs : mag (X 0 0) = mag (X 0 1) ∧ mag (X 0 2) = mag (X 0 3)
  zero : X 0 0 + X 0 1 = 0 ∧ X 0 2 + X 0 3 = 0
  physical : ∀ t ∈ Ioc 0 a, X t = momenta (Y t) ∧ mag (X t 0 + X t 1) = t

variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)
include H
theorem data :
    ∀ᶠ s in 𝓝[>] (0:ℝ), X s = momenta (Y s) ∧ HardBand d D (X s) ∧
      X s 0+X s 1+(X s 2+X s 3)=0 ∧ mag (X s 0+X s 1)=s ∧ Aligned (X s) (X 0) s := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds H.length)]
    with s hs hsa
  change 0<s at hs
  change s<a at hsa
  obtain ⟨z,b⟩ := H.physical s ⟨hs,hsa.le⟩
  have u (i : ℕ) := H.fixed.fixed i s ⟨hs.le,hsa.le⟩
  have C : X s 0+X s 1+(X s 2+X s 3)=0 := by
    rw [z,← add_assoc]
    exact (Y s).conservation
  have r : mag (X s 2+X s 3)=s := by
    rw [eq_neg_of_add_eq_zero_right C,mag_flip,b]
  have p (n : ℕ) (h : n<4) := H.lower.trans_le (H.refband n h).1
  refine ⟨z,?_,C,b,⟨u 0,u 1,H.pairs.1,p 0 (by decide),b,?_⟩,
    ⟨u 2,u 3,H.pairs.2,p 2 (by decide),r,?_⟩⟩
  · intro i hi
    unfold Band
    rw [u]
    exact H.refband i hi
  · rw [H.zero.1]; simp [mag,scalar]
  · rw [H.zero.2]; simp [mag,scalar]

variable (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
include pot hg
set_option maxHeartbeats 1000000 in
theorem full_window (w : Cutoffs) :
    Tendsto (fun s => test p.m s (fun t => dyson4 w p p.BG (Y t)) -
      diagonal p s (X 0) w w) (𝓝[>] 0) (𝓝 0) := by
  have C : X 0 0 + X 0 1 + (X 0 2 + X 0 3) = 0 := by rw [H.zero.1,H.zero.2,zero_add]
  have a₀ := neg_pos.mpr w.ha
  have q := moving_cut p g pot hg a₀ H.lower H.upper X (fun _ => w.b)
    ((data H).mono fun _ u => ⟨u.2.1,u.2.2.1,u.2.2.2.1,w.hb⟩)
  have res : Tendsto (fun s => residual p (X s) s w) (𝓝[>] 0) (𝓝 0) := by
    simpa only [throughCut,Window.Late.cut,dite_eq_left w.hb,neg_neg] using q
  have u := other_zero w p g pot hg H.length H.fixed H.crossed
  have v := disappears p.m res
  rw [← add_zero (0:ℂ)]
  apply (u.add v).congr'
  filter_upwards [nearby p.m (data H),self_mem_nhdsWithin] with s ht hs
  have c := channel w p X hs H.lower H.refband C (fun t t' => (ht t t').2.2.2.2)
  rw [← c,subtract]
  let A := fun t => complementary w p (X t)
  let E := fun t => residual p (X t) t w
  change test p.m s A + test p.m s E = _
  have add : test p.m s A + test p.m s E = test p.m s (fun t => A t + E t) := by
    unfold test samples
    ring
  rw [add]
  apply Probe.agree
  intro x hx
  obtain ⟨_,f,_,B,_,_,_⟩ := certificate p g pot hg
  have eq := ((Action.settles B.1 p.scale_pos p.principal B.2.1).2.2.2 B.2.2).1
  have k : f 0 = p.BG := by rw [eq]; simp [driven,Model.BG,Model.m]
  have l := two_ledgers B w (Y x)
  rw [k] at l
  simp only [A,E,dyson4,complementary,Window.Late.residual,(ht x hx).1,momenta,l,collapsed_part]
  abel
end MWZ.Probe
