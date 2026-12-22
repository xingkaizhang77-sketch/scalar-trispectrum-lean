module
public import MWZ.LocalAngle
/-! A full asymptotic identity, tested without finite differences
or a subsequence. The remainder retains all other routings. -/
open Complex Filter Clock Clock.Bulk Asymptotics Set
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Local
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed MWZ.Link
variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)
    (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
include H pot hg
set_option maxHeartbeats 1200000 in
theorem unfiltered (w : Cutoffs) :
    Tendsto (fun s => dyson4 w p p.BG (Y s) - diagonal p s (X 0) w w)
      (𝓝[>] 0) (𝓝 (constantPart w p (X 0) + complementary w p (X 0))) := by
  have C : X 0 0 + X 0 1 + (X 0 2 + X 0 3) = 0 := by rw [H.zero.1,H.zero.2,zero_add]
  have a₀ := neg_pos.mpr w.ha
  have q := moving_cut p g pot hg a₀ H.lower H.upper X (fun _ => w.b)
    ((data H).mono fun _ u => ⟨u.2.1,u.2.2.1,u.2.2.2.1,w.hb⟩)
  have res : Tendsto (fun s => residual p (X s) s w) (𝓝[>] 0) (𝓝 0) := by
    simpa only [throughCut,Window.Late.cut,dite_eq_left w.hb,neg_neg] using q
  have c := complement w p g pot hg isCompact_Icc H.fixed H.crossed 0
    (left_mem_Icc.mpr H.length.le)
  have r : Tendsto (fun t => complementary w p (X t)) (𝓝[>] 0) (𝓝 (complementary w p (X 0))) := c.mono_of_mem_nhdsWithin (by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds H.length)] with x hx hxa
    exact ⟨le_of_lt hx,le_of_lt hxa⟩)
  have t : Tendsto (fun x : ℝ => x^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).pow 2
  have e := (angle w p X H.lower H.refband C ((data H).mono fun _ u => u.2.2.2.2)).trans_tendsto t
  have v := (((e.add res).add_const (constantPart w p (X 0))).add r)
  simp only [zero_add] at v
  apply v.congr'
  filter_upwards [data H,self_mem_nhdsWithin] with x ht hx
  obtain ⟨_,f,_,B,_,_,_⟩ := certificate p g pot hg
  have eq := ((Action.settles B.1 p.scale_pos p.principal B.2.1).2.2.2 B.2.2).1
  have k : f 0 = p.BG := by rw [eq]; simp [driven,Model.BG,Model.m]
  have l := two_ledgers B w (Y x)
  rw [k] at l
  simp only [dyson4,complementary,Window.Late.residual,ht.1,momenta,l,collapsed_part,
    split_channel w p hx H.lower H.refband C]
  abel
end MWZ.Local
