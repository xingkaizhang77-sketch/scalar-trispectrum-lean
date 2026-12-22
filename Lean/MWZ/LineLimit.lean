module
public import MWZ.LineSource
/-! Withdraw the soft-line cutoffs before scaling the physical soft
momentum. Retain the local particular solution on both SK branches. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.External
open MWZ.Window MWZ.Window.Split Clock.Bulk.SoftRetarded MWZ.FiniteCollapsed

structure Physical (p : Model) (P : Bool → Wave) : Prop where
  growth : ∀ b, linearGrowth (P b)
  asymptote : ∀ b, reads 1 p.l p.m p.c (BD.g p.l p.m) (P b)
  actual : ∀ j : Vec, 0<mag j → ∀ b : Bool, ∀ t : ℝ, t < 0 →
    Tendsto (fun w => lineAt w p j false b t) endFilter
      (𝓝 (pref p * rescale (mag j) p.l (P b) t))

theorem produce (p : Model) (hl : 0<p.l) : ∃ P, Physical p P := by
  obtain ⟨U,V,hu,hv,hg,hf,h⟩ := physical_lines p.l p.m p.c hl (Action.mu_pos p.principal).ne'
  refine ⟨(fun b => if b then U else V),fun b => ?_,fun b => ?_,?_⟩
  · cases b
    · exact hv
    · exact hu
  · cases b
    · exact hf
    · exact hg
  intro j hj b t ht
  have a : Tendsto Cutoffs.a endFilter atBot := tendsto_iff_comap.mpr inf_le_left
  have d : Tendsto Cutoffs.b endFilter future := tendsto_iff_comap.mpr inf_le_right
  have r := h (vacuumAt p hj) id a d t ht
  have u : Tendsto (fun w => orderedAt w p hj b t) endFilter
      (𝓝 (rescale (mag j) p.l (if b then U else V) t)) := by
    cases b
    · exact r.2
    · exact r.1
  apply (u.const_mul (pref p)).congr'
  filter_upwards [a.eventually (eventually_le_atBot t),
    d.eventually (Ioo_mem_nhdsLT ht)] with w x y
  exact (ordered w p hj b ⟨x,y.1.le⟩).symm

variable (p : Model) (P : Bool → Wave) (b : Bool)
def removed (k t : ℝ) := pref p * rescale k p.l (P b) t
def particular (k t : ℝ) := pref p * localTerm (-p.l) p.m I (extNorm k) t
def softScale (k : ℝ) := (k:ℂ)^(-(3/2:ℂ)+ix p.l)
def measured (k t : ℝ) := (removed p P b k t - particular p k t) / softScale p k
def channel (k v : ℝ) := pref p * p.c * BD.g p.l p.m v * (k:ℂ)^ix v

theorem expand {k t : ℝ} (hk : 0<k) (ht : t<0) :
    measured p P b k t = (∑ u : Bool, channel p k (index p.m u) * Bulk.power (Δ (index p.m u)) t)
      + pref p * (Bulk.power (3/2) t * gap p.l p.m p.c (P b) (k*t)) := by
  have e (v : ℝ) : Bulk.power (3/2) t * (↑(-k*t:ℝ):ℂ)^ix v =
      (k:ℂ)^ix v * Bulk.power (Δ v) t := by
    rw [show -k*t = k*(-t) by ring,ofReal_mul,mul_cpow_ofReal_nonneg hk.le (neg_pos.mpr ht).le,
      Bulk.power,Bulk.power,Δ,cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne')]
    ring
  rw [← softError_eq _ _ _ _ hk ht,softError,measured,removed,particular,softScale,oscillations]
  simp only [Fintype.sum_bool,index,ite_true,Bool.false_eq_true,ite_false,channel]
  linear_combination pref p * p.c * BD.g p.l p.m p.m * e p.m +
    pref p * p.c * BD.g p.l p.m (-p.m) * e (-p.m)
end MWZ.External
