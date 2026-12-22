module
public import MWZ.LinkClasses
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Late
variable {w : Cutoffs} {M : Model} {i : Vec} {v u : V} {x : ℝ}
abbrev intv (w : Cutoffs) := Icc w.a w.b
def cv (w : Cutoffs) (v : V) := ∀ s, ContinuousOn (v s) (intv w)
lemma vc.cut (h : vc v) (w : Cutoffs) : cv w v :=
  fun s => (h s).mono (fun _ ht => ht.2.trans_lt w.hb)
lemma cv.plus (h : cv w u) (k : cv w v) : cv w (u+v) := fun s => (h s).add (k s)
lemma cv.times (h : cv w u) (k : cv w v) : cv w (times u v) := fun s => (h s).mul (k s)
lemma box_one {f : Wave} (h : ContinuousOn f (intv w)) : Integrable f (window w) := by
  have a := h.integrableOn_compact (μ := window w) isCompact_Icc
  unfold IntegrableOn at a
  rwa [Measure.restrict_eq_self_of_ae_mem (support w)] at a

lemma Dcont (M : Model) (hi : 0 < mag i) (s b : Bool) (w : Cutoffs) :
    ContinuousOn (fun z : ℝ × ℝ => lineD M i s z.1 b z.2) (intv w ×ˢ intv w) := by
  have h := BD.Schlafli.free hi (Action.mu_pos M.principal).ne'
  exact (Dyson.conformal w).line_continuous
    (fun t ht => (h.d t ht).continuousAt.continuousWithinAt) s b

lemma cker (M : Model) (hi : 0 < mag i) (s b : Bool) (h : cv w v) :
    ContinuousOn (fun z : ℝ × ℝ => ph b * lineD M i s z.1 b z.2 * v b z.2)
      (intv w ×ˢ intv w) :=
  (continuousOn_const.mul (Dcont M hi s b w)).mul
    ((h b).comp continuous_snd.continuousOn fun _ ht => ht.2)
lemma cjoin (M : Model) (hi : 0 < mag i) (h : cv w v) : cv w (join w (lineD M i) v) := by
  intro s
  unfold join op
  apply continuousOn_finsetSum
  intro b _
  have H := cker M hi s b h
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn H
  apply continuousOn_of_dominated (bound := fun _ => C)
  · intro t ht
    exact (box_one (w := w) (H.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hy => ⟨ht,hy⟩)).aestronglyMeasurable
  · intro t ht
    exact (support w).mono fun y hy => hC (t,y) ⟨ht,hy⟩
  · exact integrable_const _
  · exact (support w).mono fun y hy =>
      H.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht => ⟨ht,hy⟩

lemma join_sum (M : Model) (hi : 0 < mag i) (hu : cv w u) (hv : cv w v)
    (s : Bool) (hx : inside w x) :
    join w (lineD M i) (u+v) s x = join w (lineD M i) u s x + join w (lineD M i) v s x := by
  unfold join op
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  have r {v : V} (h : cv w v) :
      Integrable (fun y => ph b*lineD M i s x b y*v b y) (window w) :=
    box_one ((cker M hi s b h).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hy => ⟨hx,hy⟩)
  simp only [Pi.add_apply,mul_add,integral_add (r hu) (r hv)]
lemma jcong (D : Bond) (s : Bool) (x : ℝ) (h : ∀ b y, inside w y → u b y = v b y) :
    join w D u s x = join w D v s x := by
  apply op_congr
  intro b y hy
  rw [h b y hy]

def piece (M : Model) (i : Vec) (v : V) (s : Bool) (x : ℝ) (b : Bool) : Wave :=
  fun y => ph b * lineD M i s x b y * v b y / (y:ℂ)^4
lemma partial_line (s b : Bool) (hi : 0 < mag i) (hx : inside w x) (h : cv w v) :
    (∫ y in w.a..w.b, piece M i v s x b y) =
      (∫ y in w.a..x, piece M i v s x b y) + (∫ y in x..w.b, piece M i v s x b y) := by
  have c : ContinuousOn (piece M i v s x b) (intv w) := by
    refine ContinuousOn.div ?_ (continuous_ofReal.pow 4).continuousOn ?_
    · exact (cker M hi s b h).comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hy => ⟨hx,hy⟩
    · intro y hy
      exact pow_ne_zero _ (ofReal_ne_zero.mpr (inside.neg hy).ne)
  symm
  apply intervalIntegral.integral_add_adjacent_intervals
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.1]
    exact c.mono (Icc_subset_Icc_right hx.2)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.2]
    exact c.mono (Icc_subset_Icc_left hx.1)

def Bmode (M : Model) (i : Vec) := BD.Schlafli.mode (mag i) M.m
def Bdual (M : Model) (i : Vec) : Wave := fun x => I*conj (Bmode M i x)

lemma earlier (v : V) (s : Bool) (hx : w.a ≤ x) :
    (∫ y in w.a..x, piece M i v s x true y) =
      Bmode M i x * (∫ y in w.a..x, InIn.density (Bdual M i) (v true) y) ∧
    (∫ y in w.a..x, piece M i v s x false y) =
      -Bdual M i x * (∫ y in w.a..x, InIn.density (Bmode M i) (v false) y) := by
  constructor <;> rw [← intervalIntegral.integral_const_mul] <;> apply intervalIntegral.integral_congr
  all_goals
    intro y hy
    rw [uIcc_of_le hx] at hy
    rcases hy.2.eq_or_lt with h|h
    · subst y; cases s <;> simp [piece,ph,sign,lineD,heavy_eq,QFT.InIn.propagator,
        Bdual,Bmode,InIn.density] <;> ring
    · cases s <;> simp [piece,ph,sign,lineD,heavy_eq,QFT.InIn.propagator,h,
        Bdual,Bmode,InIn.density] <;> ring

lemma later (v : V) (hx : x ≤ w.b) :
    (∫ y in x..w.b, piece M i v true x true y) =
      Bdual M i x * (∫ y in x..w.b, InIn.density (Bmode M i) (v true) y) ∧
    (∫ y in x..w.b, piece M i v false x false y) =
      -Bmode M i x * (∫ y in x..w.b, InIn.density (Bdual M i) (v false) y) := by
  constructor <;> rw [← intervalIntegral.integral_const_mul] <;> apply intervalIntegral.integral_congr
  all_goals
    intro y hy
    rw [uIcc_of_le hx] at hy
    simp [piece,ph,sign,lineD,heavy_eq,QFT.InIn.propagator,not_lt.mpr hy.1,
      Bdual,Bmode,InIn.density]
    ring
lemma opposite (w : Cutoffs) (x : ℝ) (v : V) :
    (∫ y in w.a..w.b, piece M i v true x false y) =
      -Bdual M i x * (∫ y in w.a..w.b, InIn.density (Bmode M i) (v false) y) ∧
    (∫ y in w.a..w.b, piece M i v false x true y) =
      Bmode M i x * (∫ y in w.a..w.b, InIn.density (Bdual M i) (v true) y) := by
  constructor <;> rw [← intervalIntegral.integral_const_mul] <;> apply intervalIntegral.integral_congr
  all_goals
    intro y _
    simp [piece,ph,sign,lineD,heavy_eq,QFT.InIn.propagator,Bdual,Bmode,InIn.density]
    ring

theorem solve_join {k m : ℝ} {L : Bulk.Kernel k (Δ m)}
    (h1 : L.u = Bmode M i) (h2 : L.v = Bdual M i)
    (hi : 0 < mag i) (hv : cv w v) (s : Bool) (hx : inside w x) :
    join w (lineD M i) v s x =
      if s then SoftRetarded.plus L w.a w.b (v true) (v false) x
      else SoftRetarded.minus L w.a w.b (v true) (v false) x := by
  have e : join w (lineD M i) v s x =
      (∫ y in w.a..w.b, piece M i v s x true y) + (∫ y in w.a..w.b, piece M i v s x false y) := by
    simp only [join,op,Fintype.sum_bool,density w (hx.1.trans hx.2),piece]
  rw [e]
  have a := earlier (M := M) (i := i) (w := w) v s hx.1
  have b := later (M := M) (i := i) (w := w) v hx.2
  have c := opposite (M := M) (i := i) w x v
  cases s
  · rw [c.2,partial_line false false hi hx hv,a.2,b.2]
    simp only [Bool.false_eq_true,ite_false,SoftRetarded.minus,h1,h2]
    ring
  · rw [partial_line true true hi hx hv,a.1,b.1,c.1]
    simp only [ite_true,SoftRetarded.plus,h1,h2]
    ring
end MWZ.Link
