module
public import MWZ.GeneralPrescription
/-! The unexpanded, full BD channel at fixed physical momentum and common
late endpoint. Both histories are genuine tilted time integrals with
opposite branch angles, independent negative-frequency continuation and
ordered contractions. The real comparison is the original selected Dyson
ledger, still containing its entire reference contribution. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA
open MWZ.Window MWZ.Spectrum MWZ.Pure MWZ.GeneralDiff
open MWZ.Sector (clip ray)
open MWZ.ExchangeDiff (surface closing)

def contour (w : Cutoffs) (p : Model) (K : Mom) (θ s e y : ℝ) :=
  LogPlane.channel (ray (clip w y) θ) p K s e 0 collapsed

def full (w : Cutoffs) (p : Model) (K : Mom) (θ s e : ℝ) :=
  Sector.sum w θ p K s e 0 collapsed

def axis (w : Cutoffs) (p : Model) (K : Mom) (e : ℝ) :=
  limUnder atBot (fun y => General.original (clip w y) p K e)

def subtraction (w : Cutoffs) (p : Model) (K : Mom) (s e : ℝ) :=
  limUnder atBot (fun y => General.reference (clip w y) p K s e)

def anchor (w : Cutoffs) (p : Model) (K : Mom) (s : ℝ) :=
  limUnder pos0 (subtraction w p K s)

variable {d D θ s e : ℝ} (w : Cutoffs) {p : Model} {K : Mom}
   (hθ : Allowed θ θ) (hd : 0<d) (hD : 0<D) (cfg : Config d D K)
   (hs : 0<s) (sm : s≤d/4) (eq : mag (K 0+K 1) = s) (f : General.Fixed p K s)

include hθ hd cfg hs sm
theorem past (p : Model) (he : 0≤e) :
    Tendsto (contour w p K θ s e) atBot (𝓝 (full w p K θ s e)) :=
  ray_limit w hθ p hd cfg hs sm he

include eq f in
theorem axis_past (he : 0<e) :
    Tendsto (fun y => General.original (clip w y) p K e) atBot (𝓝 (full w p K θ s e)) := by
  apply (GeneralDiff.axis w hθ p hd cfg hs sm he).congr
  intro y
  exact (f.ledger (clip w y)).regulated cfg eq e

omit hs sm in
theorem uniform_damping (p : Model) (hw : -1 ≤ w.b) :
    ∃ C : ℝ, 0≤C ∧ ∀ u e : ℝ, 0<u → u≤d/4 → 0≤e →
      ‖full w p K θ u 0 - full w p K θ u e‖ ≤ C * (2*e/(-w.b)^12) := by
  obtain ⟨C,c,b⟩ := GeneralDiff.channel 1 (D:=D) hθ p hd (S:=collapsed) (fun _ i => i)
  refine ⟨C,c,fun u e hu l he => ?_⟩
  simpa only [ExchangeDiff.diff,zero_add,pow_one,full] using b w hw cfg hu l he le_rfl

theorem off (p : Model) (hw : -1 ≤ w.b) :
    Tendsto (full w p K θ s) pos0 (𝓝 (full w p K θ s 0)) := by
  obtain ⟨C,_,b⟩ := uniform_damping w hθ hd cfg p hw
  have l : Tendsto (fun e : ℝ => C*(2*e/(-w.b)^12)) pos0 (𝓝 0) := by
    simpa using (((show Tendsto (fun e : ℝ => e) pos0 (𝓝 0) from nhdsWithin_le_nhds).const_mul 2).div_const
      ((-w.b)^12)).const_mul C
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' _ l
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [norm_sub_rev]
  exact b s e hs sm (mem_Ioi.mp he).le

include eq f in
theorem axis_limit (hw : -1 ≤ w.b) :
    Tendsto (axis w p K) pos0 (𝓝 (full w p K θ s 0)) := by
  apply (off w hθ hd cfg hs sm p hw).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (axis_past w hθ hd cfg hs sm eq f (mem_Ioi.mp he)).limUnder_eq.symm

include hD in
theorem ref_past (p : Model) (he : 0<e) (le : e≤1) :
    Tendsto (fun y => General.reference (clip w y) p K s e) atBot
      (𝓝 (full w p K θ s e - remainder w p K s e)) :=
  approx_limit w hθ p hd hD cfg hs sm he le

include hD in
theorem ref_value (p : Model) (he : 0<e) (le : e≤1) :
    subtraction w p K s e = full w p K θ s e - remainder w p K s e :=
  (ref_past w hθ hd hD cfg hs sm p he le).limUnder_eq

include hD in
theorem ref_off (p : Model) {x : ℝ} (hx : 0<x) (lx : x≤1) :
    Tendsto (subtraction (surface x) p K s) pos0
      (𝓝 (full (surface x) p K θ s 0 - R p K s 0 x)) := by
  obtain ⟨B,b,h⟩ := surface_bound p hd hD 1
  have hw : -1 ≤ (surface x).b := by rw [closing hx];linarith
  have l := (first_bound (h _ cfg s hs sm x hx lx) b).1
  rw [R,ite_eq_left rfl]
  apply ((off (surface x) hθ hd cfg hs sm p hw).sub l).congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
  exact (ref_value _ hθ hd hD cfg hs sm p he.1 he.2.le).symm

include hD in
theorem same_surface (p : Model) {x : ℝ} (hx : 0<x) (lx : x≤1) :
    full (surface x) p K θ s 0 - anchor (surface x) p K s = R p K s 0 x := by
  rw [anchor,(ref_off hθ hd hD cfg hs sm p hx lx).limUnder_eq,sub_sub_cancel]

end MWZ.BDOrderA
