module
public import MWZ.BDOrderALower
/-! Fixed real surface discrepancy between the original equal-length
SK arm (including its subtraction) and its reduced flat density. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA.Native
open MWZ.Moving MWZ.Window MWZ.Window.Split MWZ.Orders
open MWZ.Spectrum (pos0)
set_option maxHeartbeats 650000
variable {b : ℝ} {hb : b<0} {F G H : Cutoffs → ℂ} {c d : ℂ}

lemma Frozen.add (f : Frozen F hb c) (g : Frozen G hb d) :
    Frozen (fun w => F w + G w) hb (c+d) := by
  obtain ⟨_,a,x⟩ := f
  obtain ⟨_,l,y⟩ := g
  exact ⟨_,a.add l,fun w hw => congrArg₂ (·+·) (x w hw) (y w hw)⟩

lemma Frozen.sub (f : Frozen F hb c) (g : Frozen G hb d) :
    Frozen (fun w => F w - G w) hb (c-d) := by
  obtain ⟨_,a,x⟩ := f
  obtain ⟨_,l,y⟩ := g
  exact ⟨_,a.sub l,fun w hw => congrArg₂ (·-·) (x w hw) (y w hw)⟩

lemma Frozen.scale (f : Frozen F hb c) (d : ℂ) :
    Frozen (fun w => d * F w) hb (d*c) := by
  obtain ⟨_,a,x⟩ := f
  exact ⟨_,a.scale d,fun w hw => congrArg (d * ·) (x w hw)⟩

lemma Frozen.atMean (f : Frozen F hb c) : At F b c := by
  obtain ⟨_,a,x⟩ := f
  exact fixedMean hb a (fun w _ hw => x w hw)

lemma Frozen.cont (f : Frozen F hb c) : ContinuousOn (sampleAt F (-b)) (Ici (-b)) := by
  obtain ⟨M,a,x⟩ := f
  have h := neg_pos.mpr hb
  apply (a.reg _ h).congr
  intro t ht
  have ht' := h.trans_le ht
  simp only [sampleAt,dite_eq_left (And.intro h ht'),neg_neg]
  exact (x ⟨-t,b,neg_lt_zero.mpr ht',hb⟩ (neg_le.mp ht)).symm

theorem Frozen.change (k : Frozen G hb c) (t : Stable F d)
    (h : ∀ w : Cutoffs, w.a≤w.b → H w = F w + G w) :
    Twice pos0 atBot (fun e T => mean H e (T,b) - mean F e (T,b)) c := by
  obtain ⟨W,u,v⟩ := k.atMean
  refine ⟨W,u,?_⟩
  filter_upwards [v] with e g
  apply g.congr'
  filter_upwards [eventually_le_atBot b] with T hT
  have s := neg_pos.mpr hb
  have j := neg_le_neg hT
  have a (x : ℝ) (hx : -b≤x) : sampleAt H (-b) x = sampleAt F (-b) x + sampleAt G (-b) x := by
    have p := s.trans_le hx
    simp only [sampleAt,dite_eq_left (And.intro s p),neg_neg]
    exact h ⟨-x,b,neg_lt_zero.mpr p,hb⟩ (neg_le.mp hx)
  have z : uIcc (-b) (-T) ⊆ Ici (-b) := by rw [uIcc_of_le j];exact Icc_subset_Ici_self
  have l := (show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn
    (s:=uIcc (-b) (-T))
  have eq : (∫ x in -b..-T, weightAt e x * sampleAt H (-b) x) =
      ∫ x in -b..-T, weightAt e x * sampleAt F (-b) x + weightAt e x * sampleAt G (-b) x := by
    apply intervalIntegral.integral_congr
    intro x hx
    simp only [a _ (z hx),mul_add]
  simp only [mean,a _ j,eq,mul_add]
  rw [intervalIntegral.integral_add (f:=fun t => weightAt e t * sampleAt F (-b) t)
    (g:=fun t => weightAt e t * sampleAt G (-b) t)
    (l.mul ((t.reg _ s).mono z)).intervalIntegrable
    (l.mul (k.cont.mono z)).intervalIntegrable]
  ring

variable (p : Model) {j : Vec} (hj : 0<mag j) (q a : Bool) {v : ℝ} (hv : v^2=p.m^2)
include hv hj
lemma end_frozen (y : Bool) (hb : b<0) :
    Frozen (endPiece p hj q y a v) hb (turned p hj q y a v b) := by
  have z : Stable (turn p hj q y a v) 0 := by
    cases a
    · simpa [show turn p hj q y false v = fun _ => 0 from funext fun _ => sub_self _] using
        (Stable.future (B:=fun _ => 0) (y:=0) tendsto_const_nhds)
    exact paired p hj q hv y
  have u := frozenOrdinary hb z (((turn_limit p hj q y a hv).2 b hb).1)
  simpa only [sub_zero,show endPiece p hj q y a v = fun w => turn p hj q y a v w - localEdge w p hj q y a v w.a from rfl] using u.sub (lower_frozen p hj q y hv a hb)

theorem before_gap (b : ℝ) (hb : b<0) :
    Twice pos0 atBot (fun e T => realBefore p j q a v e (T,b) - realFlat p j q a v e (T,b))
      (realGap p hj q a v b) := by
  have w {i : Vec} (h : 0<mag i) :=
    (end_frozen p h q a hv true hb).add (end_frozen p h q a hv false hb)
  have t : Frozen (upperLower p hj q a v) hb (realGap p hj q a v b) :=
    ((w hj).add (w (flip_pos hj))).scale _
  exact t.change (Orders.flat p hj q a v) (before_at p hj q a hv)

theorem gap_zero : Tendsto (realGap p hj q a v) future (𝓝 0) := by
  have w {i : Vec} (h : 0<mag i) :=
    (turn_limit p h q true a hv).1.add (turn_limit p h q false a hv).1
  unfold realGap
  simpa only [add_zero,mul_zero] using
    ((w hj).add (w (flip_pos hj))).const_mul (-(Moving.phase a * multiplier p)/(2*Δ v))
end MWZ.BDOrderA.Native
