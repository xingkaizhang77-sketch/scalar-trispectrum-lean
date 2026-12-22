module
public import MWZ.QuarticClosed
/-! The full graph to the finite coefficient, with all three limit statements made explicit. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}

open MWZ.FiniteCollapsed
variable {g : Action.Grad} {pot f u : Wave} (h : EOM p g pot f u)
    (hl : 0<p.l) {i : ℝ → Vec} {j : Vec} (hi : ∀ k:ℝ, 0<k → mag (i k)=k)
    (hj : mag j=1)

def result (p : Model) (z : ℂ) (i : ℝ → Vec) (j : Vec) (v : ℝ) :=
  limUnder future fun B => limUnder pos0 fun e => read p z i j v e B

include h hl hi hj

theorem past {v : ℝ} (hv : v^2=p.m^2) (hw : -1≤B) (hb : B<0) :
    Tendsto (fun e => read p (f 0) i j v e B) pos0 (𝓝 (surface p j v B)) := by
  apply (past_limit p v hj (Moving.ne p hv) hw hb).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (recovered h hl hi hj he hb hv).symm

theorem endpoint_limit {v : ℝ} (hv : v^2=p.m^2) :
    Tendsto (fun B => limUnder pos0 fun e => read p (f 0) i j v e B)
      future (𝓝 (value p v)) := by
  have y := future_limit p v hj (Moving.ne p hv)
  rw [closed p v hj] at y
  apply y.congr'
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with B hB
  exact (past h hl hi hj hv hB.1.le hB.2).limUnder_eq.symm

theorem from_wick {v : ℝ} (hv : v^2=p.m^2) :
    result p (f 0) i j v = value p v :=
  (endpoint_limit h hl hi hj hv).limUnder_eq

theorem hierarchy {v : ℝ} (hv : v^2=p.m^2) :
    (∀ e B, 0<e → B<0 → Tendsto (Triad.sample v (residual p (f 0) i j e B)) pos0
      (𝓝 (coeff p e B v))) ∧
    (∀ B, -1≤B → B<0 → Tendsto (fun e => read p (f 0) i j v e B) pos0
      (𝓝 (surface p j v B))) ∧
    Tendsto (fun B => limUnder pos0 fun e => read p (f 0) i j v e B)
      future (𝓝 (value p v)) :=
  ⟨fun _ _ he hb => probe h hl hi hj he hb hv,fun _ => past h hl hi hj hv,
    endpoint_limit h hl hi hj hv⟩

def wave (p : Model) (e B k : ℝ) :=
  background p e B + R p k * (tone p.m k * coeff p e B p.m +
    tone (-p.m) k * coeff p e B (-p.m))

theorem both_charges (he : 0<e) (hb : B<0) :
    Tendsto (fun k => (graph p (f 0) (i k) j true e B + graph p (f 0) (i k) j false e B -
      (wave p e B k + conj (wave p e B k))) / R p k) pos0 (𝓝 0) := by
  obtain ⟨P,hp⟩ := External.produce p hl
  have n := (sum_error hp he hb).norm
  have m := n.add n
  rw [norm_zero,zero_add] at m
  apply squeeze_zero_norm' _ m
  filter_upwards [eventually_small] with k hk
  have y : whole p e B k = wave p e B k + R p k * remainder p P e B k := by
    rw [sum_split hp he hb hk,wave,mul_add,add_assoc]
  rw [graph_eq h hp (hi k hk.1) hj hk.1 hb,graph_reverse h hp (hi k hk.1) hj hk.1 hb,y,
    map_add,add_add_add_comm,add_sub_cancel_left,norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr (R_ne p hk.1))).2
  exact (norm_add_le _ _).trans_eq (by rw [Complex.norm_conj,norm_mul];ring)
end MWZ.Quartic
