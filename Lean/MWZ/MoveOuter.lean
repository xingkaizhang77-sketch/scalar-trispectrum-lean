module
public import MWZ.MoveNonlocal
/-! Integrate the switched result against an arbitrary regular opposite
vertex. Exact on a shared finite interval. For the endpoint reading the
opposite interval and test are held fixed. -/
open Complex MeasureTheory Filter Set Clock Clock.Bulk Clock.Bulk.SK
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Moving
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed
variable (p : Model) {j : Vec} (hj : 0 < mag j) (q y b : Bool) (s : ℝ)

def localBulk (w : Cutoffs) (t : ℝ) :=
  ∑ u : Bool, ∑ d : Bool, Bulk.power (Δ (-index p.m d)) t *
    bulkOnly p (j := j) q y b s u d w t

def projectedEdge (w : Cutoffs) (t : ℝ) :=
  ∑ u : Bool, ∑ d : Bool, Bulk.power (Δ (-index p.m d)) t *
    errors p hj q y b s u d w

def interiorTrace (w : Cutoffs) (t : ℝ) :=
  I/(2*((p.m:ℂ)^2+9/4)) * traceAt w p hj q y b t

theorem joined_switch (w : Cutoffs) (hs : 0 < s) {t : ℝ} (ht : t ∈ Icc w.a w.b) :
    actualSK w p hj q y b s t - localBulk p (j := j) q y b s w t -
      interiorTrace p hj q y b w t = projectedEdge p hj q y b s w t := by
  have hn := ht.2.trans_lt w.hb
  have c : cutTime w t = t := by rw [cutTime,max_eq_right ht.1,min_eq_right ht.2]
  rw [raw_ordered w p hj q y b ht hs,seam_eq w p hj q y b s hn,
    interiorTrace,add_sub_right_comm,add_sub_cancel_right,reducedSK,localBulk,projectedEdge,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← mul_sub]
  congr 1
  simp only [orderedBulk,bulkOnly,errors,pinch,c]
  ring

def outerCoeffs (F : Wave) (c : Cutoffs) (d : Bool) :=
  ∫ t in c.a..c.b, F t * Bulk.power (Δ (-index p.m d)) t

def outerBoundary (F : Wave) (c w : Cutoffs) :=
  ∑ u : Bool, ∑ d : Bool, outerCoeffs p F c d * errors p hj q y b s u d w

theorem integrated (F : Wave) (hF : Bulk.Reg F) (c w : Cutoffs)
    (sub : uIcc c.a c.b ⊆ Icc w.a w.b) (hs : 0 < s) :
    (∫ t in c.a..c.b, F t * (actualSK w p hj q y b s t -
      localBulk p (j := j) q y b s w t - interiorTrace p hj q y b w t)) =
      outerBoundary p hj q y b s F c w := by
  let G := fun u d (t : ℝ) => F t * Bulk.power (Δ (-index p.m d)) t *
    errors p hj q y b s u d w
  have i (u d : Bool) : IntervalIntegrable (G u d) volume c.a c.b :=
    ((((hF.mul (c.window 0 (-index p.m d)).cs).mono
      (c.window 0 0).neg).intervalIntegrable).mul_const _)
  have k (u : Bool) : IntervalIntegrable (fun t => ∑ d : Bool, G u d t) volume c.a c.b := by
    simp only [Fintype.sum_bool]
    exact (i u true).add (i u false)
  have r (u : Bool) :
      (∑ d : Bool, outerCoeffs p F c d * errors p hj q y b s u d w) =
      ∫ t in c.a..c.b, ∑ d : Bool, G u d t := by
    rw [intervalIntegral.integral_finsetSum (f := G u) (fun d _ => i u d)]
    simp only [outerCoeffs,G,intervalIntegral.integral_mul_const]
  rw [outerBoundary]
  simp_rw [r]
  rw [← intervalIntegral.integral_finsetSum (f := fun u t => ∑ d : Bool, G u d t) (fun u _ => k u)]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [joined_switch p hj q y b s w hs (sub ht),projectedEdge,G,Finset.mul_sum,mul_assoc]

theorem fixed_outer (F : Wave) (c : Cutoffs) :
    Reads (outerBoundary p hj q y b s F c) 0 := by
  have t (u d : Bool) := (ends_zero p hj q y b s u d).scale (outerCoeffs p F c d)
  have h := ((t true true).add (t true false)).add ((t false true).add (t false false))
  simp only [mul_zero,zero_add] at h
  apply reads_window h
  intro w _
  simp only [outerBoundary,Fintype.sum_bool,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
end MWZ.Moving
