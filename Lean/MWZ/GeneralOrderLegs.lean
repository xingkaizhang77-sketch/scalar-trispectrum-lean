module
public import MWZ.GeneralOrderCompact
/-! The two kinds of weights carried by the arms of the ordered integral. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralOrder
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order MWZ.Moving
open MWZ.Spectrum

open QFT.InIn
variable (w : Cutoffs) (p : Model) {n : ℕ}

def mode (r : ℝ) := BD.Schlafli.mode r p.m
def leg (b a : Bool) (r : ℝ) := if b then (Dyson.leg r a).v else (Dyson.leg r a).f

lemma leg_reg (b a : Bool) :
    ContinuousOn (fun z : ℝ × ℝ => leg b a z.1 z.2) (Ioi 0 ×ˢ Iio 0) := by
  intro z hz
  have h : 0<z.1 := hz.1
  cases b <;> simp only [leg,Dyson.leg,Bulk.external,light,plane,extNorm,
    Bool.false_eq_true,ite_true,ite_false] <;>
    fun_prop (disch := intros; norm_cast; positivity)

lemma mode_reg :
    ContinuousOn (fun z : ℝ × ℝ => mode p z.1 z.2) (Ioi 0 ×ˢ Iio 0) := by
  have a : ContinuousOn (Bulk.power (3/2)) (Iio 0) :=
    fun x hx => (Bulk.power_deriv _ _ hx).continuousAt.continuousWithinAt
  have b : ContinuousOn (BD.Schlafli.outgoing p.m) (Ioi 0) :=
    continuousOn_const.mul (show ContinuousOn
      (fun x => BD.Schlafli.continuation p.m (BD.Schlafli.edge x)) (Ioi 0) from
      fun x hx => (BD.Schlafli.edge_equation p.m (Action.mu_pos p.principal).ne' hx).1.continuousAt.continuousWithinAt)
  exact (a.comp continuous_snd.continuousOn fun _ (h : _ ∈ Ioi (0:ℝ) ×ˢ Iio (0:ℝ)) => h.2).mul
    (b.comp (continuous_fst.continuousOn.neg.mul continuous_snd.continuousOn)
      (fun _ h => mul_pos_of_neg_of_neg (neg_lt_zero.mpr h.1) h.2))

lemma line_cont (a : Signs n) (i j : Fin n) :
    ContinuousOn (fun z : ℝ × Times n => Dline (mode p z.1) a z.2 i j)
      (Ioi 0 ×ˢ box w n) := by
  let H (z : ℝ × Times n) := mode p z.1
  have t (l : Fin n) : Continuous (fun z : ℝ × Times n => z.2 l) :=
    (continuous_apply _).comp continuous_snd
  have b (l : Fin n) : ContinuousOn (fun z : ℝ × Times n => H z (z.2 l))
      (Ioi 0 ×ˢ box w n) :=
    (mode_reg p).comp (continuous_fst.prodMk (t l)).continuousOn
      (fun _ h => ⟨h.1,(h.2 l (mem_univ _)).2.trans_lt w.hb⟩)
  have hg := (b i).mul (b j).star
  have hl := (b i).star.mul (b j)
  have he (z : ℝ × Times n) (hz : z ∈ (Ioi (0:ℝ) ×ˢ box w n) ∩
      frontier {z : ℝ × Times n | z.2 j < z.2 i}) :
      H z (z.2 i) * conj (H z (z.2 j)) = conj (H z (z.2 i)) * H z (z.2 j) := by
    have eq : z.2 j = z.2 i := frontier_lt_subset_eq (t j) (t i) hz.2
    rw [eq,mul_comm]
  unfold Dline
  cases a i <;> cases a j <;> simp only [heavy_eq,propagator,decide_eq_true_eq]
  · exact ContinuousOn.if (fun z hz => (he z hz).symm) (hl.mono inter_subset_left)
      (hg.mono inter_subset_left)
  · exact hg
  · exact hl
  · exact ContinuousOn.if he (hg.mono inter_subset_left) (hl.mono inter_subset_left)

structure Arm (i j : ℝ → Vec) (x y : Vec) : Prop where
  hi : 0 < mag x
  hj : 0 < mag y
  l : Tendsto (fun s => mag (i s)) pos0 (𝓝 (mag x))
  r : Tendsto (fun s => mag (j s)) pos0 (𝓝 (mag y))
  dot : Tendsto (fun s => scalar (i s) (j s)) pos0 (𝓝 (scalar x y))

variable {i j : ℝ → Vec} {x y : Vec} (h : Arm i j x y)

theorem Arm.swap (h : Arm i j x y) : Arm j i y x := by
  refine ⟨h.hj,h.hi,h.r,h.l,?_⟩
  simpa only [scalar,mul_comm] using h.dot

set_option maxHeartbeats 400000 in
lemma lamp (hi : 0 < mag x) (l : Tendsto (fun s => mag (i s)) pos0 (𝓝 (mag x)))
    (a : Signs n) (t : Fin n) (b : Bool) :
    Vary (box w n) (fun s z => Window.external (i s) b (a t) (z t))
      (fun z => Window.external x b (a t) (z t)) := by
  have r (u : Vec) (hu : 0 < mag u) (z : Times n) (hz : z ∈ box w n) :
      Window.external u b (a t) (z t) = leg b (a t) (mag u) (z t) := by
    unfold Window.external leg
    rw [Dyson.external_eq (fun _ => mag u) (i := 0) hu (a t) (z t),
      Dyson.slope_eq (fun _ => mag u) (i := 0) hu (a t) ((hz t (mem_univ _)).2.trans_lt w.hb)]
    cases b <;> rfl
  have xi : Continuous (fun z : ℝ × Times n => (z.1,z.2 t)) := continuous_fst.prodMk ((continuous_apply t).comp continuous_snd)
  have c := Vary.compact (compact_box w n) hi l (fun r (z : Times n) => leg b (a t) r (z t))
    ((leg_reg b (a t)).comp xi.continuousOn
      (fun _ (h : _ ∈ Ioi (0:ℝ) ×ˢ box w n) => ⟨h.1,(h.2 t (mem_univ _)).2.trans_lt w.hb⟩))
  have P := l.eventually (lt_mem_nhds hi)
  obtain ⟨C,hC,uu⟩ := c.bound
  refine ⟨fun z hz => ?_,⟨C,hC,?_⟩,.of_forall fun _ => light_reg a t b _⟩
  · rw [r x hi z hz]
    exact (c.pt z hz).congr' (P.mono fun _ p => (r _ p z hz).symm)
  · filter_upwards [uu,P] with s d e z hz
    rw [r _ e z hz]
    exact d z hz

lemma vertex (a : Signs n) (t : Fin n) (k : Source) :
    Vary (box w n) (fun _ z => ins p k (a t) (z t)) (fun z => ins p k (a t) (z t)) :=
  Vary.const (compact_box w n) (insertion_reg p a t k)

include h
lemma charge (a : Signs n) (t : Fin n) (q : Bool) (o : Option Bool) :
    Vary (box w n) (fun s z => ins p (.charged q o (i s) (j s)) (a t) (z t))
      (fun z => ins p (.charged q o x y) (a t) (z t)) := by
  rcases o with _|(_|_)
  · exact vertex w p a t (.charged q none Probe.unitVec Probe.unitVec)
  · exact vertex w p a t (.charged q (some false) Probe.unitVec Probe.unitVec)
  · have r (i j : Vec) (u : ℝ) :
      ins p (.charged q (some true) i j) (a t) u =
      ins p (.charged q (some true) Probe.unitVec Probe.unitVec) (a t) u * (scalar i j:ℂ) := by
        simp [ins,Window.factor,Window.fac,Probe.factor_one]
        ring
    simp only [r x y, r (i _) (j _)]
    exact (vertex w p a t (.charged q (some true) Probe.unitVec Probe.unitVec)).mul
      (Vary.scalar (continuous_ofReal.continuousAt.tendsto.comp h.dot))

lemma direct (q : Bool) (o : Option Bool) (a : Signs 1) :
    Vary (box w 1) (fun s => Split.direct p (i s) (j s) q o a) (Split.direct p x y q o a) :=
  (((Vary.const (compact_box w 1) (continuousOn_const (c:=(2:ℂ)))).mul
    (charge w p h a 0 q o)).mul (lamp w h.hi h.l a 0 _)).mul (lamp w h.hj h.r a 0 _)

lemma mixed (q b : Bool) (a : Signs 2) :
    Vary (box w 2) (fun s => Split.mixed p (i s) (j s) q b a) (Split.mixed p x y q b a) :=
  ((((vertex w p a 0 .current).mul (vertex w p a 1 (.mixing q b))).mul
    (lamp w h.hi h.l a 0 true)).mul (lamp w h.hj h.r a 1 b)).mul
      (Vary.compact (compact_box w 2) h.hj h.r (fun r z => Dline (mode p r) a z 0 1)
        (line_cont w p a 0 1))

end MWZ.GeneralOrder
