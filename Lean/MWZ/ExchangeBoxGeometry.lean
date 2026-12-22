module
public import MWZ.ExchangeBoxWick

/-! A physical family for Appendix B. Changes in the hard triangle and
in the diagonal in either contraction are retained at nonzero q. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeBox
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.Attach (Shape HB HE leftC rightC)
variable {p : Model} {K : Mom} {i j k : ℝ} {X : ℝ → Mom}

/-- First three slots are the actual hard legs, the fourth is filled by
Attach.route. q is in units of the limiting hard total energy. -/
def PhysicalPath (X : ℝ → Mom) (K : Mom) : Prop :=
  Tendsto X pos0 (𝓝 K) ∧ ∀ᶠ q in pos0, X q 0 + X q 1 + X q 2 + ray q = 0

def balance (K : Mom) (q : ℝ) : Mom := fun a =>
  if a = 2 then K a - ray q else K a

lemma ray_limit : Tendsto ray pos0 (𝓝 (0 : Vec)) := by
  have h : Continuous ray := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [ray] <;> fun_prop
  have e : ray 0 = 0 := by funext i;fin_cases i <;> rfl
  simpa only [e] using h.continuousAt.tendsto.mono_left
    (show pos0 ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)

lemma exists_path (h : K 0+K 1+K 2=0) : PhysicalPath (balance K) K := by
  refine ⟨tendsto_pi_nhds.mpr ?_,.of_forall fun q => ?_⟩
  · intro a
    by_cases ha : a=2
    · simpa only [balance,ha,ite_true,sub_zero] using ray_limit.const_sub (K 2)
    · simpa only [balance,ha,ite_false] using (tendsto_const_nhds (x := K a) (f := pos0))
  · simp only [balance,show (0:ℕ) ≠ 2 by decide,show (1:ℕ) ≠ 2 by decide,ite_false,ite_true]
    rw [add_assoc,sub_add_cancel,h]

lemma vector_cont : Continuous mag := by
  unfold mag scalar
  fun_prop

lemma PhysicalPath.closes (h : PhysicalPath X K) : K 0 + K 1 + K 2 = 0 := by
  have t := tendsto_pi_nhds.mp h.1
  have z := (((t 0).add (t 1)).add (t 2)).add ray_limit
  rw [add_zero] at z
  exact tendsto_nhds_unique z (tendsto_const_nhds.congr' (h.2.mono fun _ a => a.symm))

lemma PhysicalPath.gap (h : PhysicalPath X K) :
    ∀ᶠ q in pos0, |mag (X q 0 + X q 1) - mag (X q 2)| ≤ q := by
  filter_upwards [h.2,self_mem_nhdsWithin] with q u hq
  have z := soft_gap (X q 0+X q 1) (X q 2)
  rwa [eq_neg_of_add_eq_zero_left u,mag_flip,radial (mem_Ioi.mp hq)] at z

lemma PhysicalPath.rotate (h : PhysicalPath X K) :
    PhysicalPath (fun q => Attach.cycle (X q)) (Attach.cycle K) := by
  refine ⟨((show Continuous Attach.cycle by
    apply continuous_pi
    intro n
    unfold Attach.cycle
    split_ifs <;> fun_prop).continuousAt.tendsto.comp h.1),?_⟩
  filter_upwards [h.2] with q u
  change X q 1 + X q 2 + X q 0 + ray q = 0
  rw [← u]
  abel

structure BandPath (d D : ℝ) (K : Mom) (q : ℝ) : Prop extends Band3 d D K where
  link : 0 < mag (K 0 + K 1)
  moved : 0 < mag (K 0 + ray q)

lemma controls (sh : Shape K i j k) (h : Tendsto X pos0 (𝓝 K)) :
    ∃ d D, ∀ᶠ q in pos0, BandPath d D (X q) q := by
  obtain ⟨d,D,b⟩ := range3 sh
  have t := tendsto_pi_nhds.mp h
  have ready (a : ℕ) (g : Window.Late.Band d D (K a)) :
      ∀ᶠ q in pos0, Window.Late.Band (d/2) (D+D) (X q a) :=
    (vector_cont.continuousAt.tendsto.comp (t a)).eventually
      (Icc_mem_nhds ((half_lt_self b.lo).trans_le g.1)
        (g.2.trans_lt (lt_add_of_pos_right _ b.hi)))
  have w := (t 0).add ray_limit
  rw [add_zero] at w
  refine ⟨d/2,D+D,?_⟩
  filter_upwards [ready 0 b.x,ready 1 b.y,ready 2 b.z,
    (vector_cont.continuousAt.tendsto.comp ((t 0).add (t 1))).eventually (lt_mem_nhds (pair sh)),
    (vector_cont.continuousAt.tendsto.comp w).eventually (lt_mem_nhds (hard0 sh))]
    with q a c f j r
  exact ⟨⟨half_pos b.lo,add_pos b.hi b.hi,a,c,f⟩,j,r⟩

lemma leg_move {x : Vec} (hx : 0 < mag x) (s b : Bool) (t : ℝ) :
    ContinuousAt (fun y => Window.external y s b t) x := by
  have h : (↑(Real.sqrt (2*mag x^3)) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by positivity)
  have hm := vector_cont
  unfold Window.external
  cases s <;> cases b <;> simp only [Light.external,Light.slope,Light.u,Light.du,
    Bool.false_eq_true,ite_false,ite_true,ix] <;> fun_prop (disch := first | exact h | positivity)

lemma prop_move {n : ℕ} {x : Vec} (p : Model) (hx : 0 < mag x)
    (a : Signs n) (t : Times n) (ht : Tilt.neg t) (l r : Fin n) :
    ContinuousAt (fun y => prop p y a t l r) x := by
  have f (i : Fin n) := (Attach.mode_cont (Action.mu_pos p.principal).ne' hx (ht i)).comp
    (f := mag) (vector_cont.continuousAt (x := x))
  simp only [prop,Dline,heavy_eq]
  cases a l <;> cases a r <;> cases decide (t r < t l) <;>
    simp only [QFT.InIn.propagator,ite_true,Bool.false_eq_true,ite_false] <;>
    first | exact (f l).mul (f r).star | exact (f l).star.mul (f r)
end MWZ.ExchangeBox
