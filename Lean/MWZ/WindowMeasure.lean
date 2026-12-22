module
public import MWZ.WindowVertex

/-! No improper integrals. The same a⁴ dη measure is used at every
insertion on a compact negative interval. A missing channel represents
a routing filter, never a zero-momentum mode. -/
open MeasureTheory Set Clock Clock.Bulk QFT.InIn
@[expose] public noncomputable section
namespace MWZ.Window

variable {n : ℕ}

def window (w : Cutoffs) := (Dyson.conformal w).measure
instance (w : Cutoffs) : IsFiniteMeasure (window w) := Dyson.Chart.finite_measure _
instance (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (base μ n) := by
  unfold base
  infer_instance

structure Spec (n : ℕ) where
  V : Fin n → Source
  k : ℕ → Vec
  dot : ℕ → Bool
  internal : ℕ → Option Vec

def Spec.Regular (s : Spec n) : Prop :=
  ∀ r k, s.internal r = some k → 0 < mag k

def external (k : Vec) (dot b : Bool) (η : ℝ) : ℂ :=
  if dot then Light.slope (fun _ => mag k) η 0 b
  else Light.external (fun _ => mag k) η 0 b

def modeAt (p : Model) : Option Vec → Wave
  | some k => BD.Schlafli.mode (mag k) p.m
  | none => fun _ => 0

def input (p : Model) (b : ℂ) (s : Spec n) : Weights n where
  V i t := sample p b t (s.V i)
  K i := external (s.k i) (s.dot i)
  h r := modeAt p (s.internal r)

def output (p : Model) (s : Spec n) : Weights n where
  V i t := factor p t (s.V i)
  K i := external (s.k i) (s.dot i)
  h r := modeAt p (s.internal r)

theorem fromEOM {p : Model} {g : Action.Grad} {pot f v : Wave} (h : EOM p g pot f v)
    (s : Spec n) : input p (f 0) s = output p s := by
  have eq := h.read.2
  simp only [input,output,eq]

def box (w : Cutoffs) (n : ℕ) : Set (Times n) :=
  univ.pi (fun _ => (Dyson.conformal w).domain)

lemma box_mem (w : Cutoffs) : ∀ᵐ t ∂base (window w) n, t ∈ box w n := by
  have h : ∀ᵐ t ∂base (window w) n, ∀ i : Fin n, t i ∈ (Dyson.conformal w).domain :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (window w)) i).ae
        (Dyson.conformal w).support
  exact h.mono fun _ ht i _ => ht i

lemma on_box {F : Times n → ℂ} {w : Cutoffs} (hf : ContinuousOn F (box w n)) :
    Integrable F (base (window w) n) := by
  have h := hf.integrableOn_compact (μ := base (window w) n)
    (isCompact_univ_pi fun _ => isCompact_Icc)
  unfold IntegrableOn at h
  change Integrable F ((base (window w) n).restrict (box w n)) at h
  rwa [Measure.restrict_eq_self_of_ae_mem (box_mem w)] at h

lemma leg_cont (k : Vec) (d a : Bool) : Continuous (external k d a) := by
  unfold external; cases d <;> cases a <;> simp [Light.external,Light.slope,Light.u,Light.du] <;> fun_prop

lemma line_cont (p : Model) (s : Spec n) (hs : s.Regular) (r : ℕ) :
    ContinuousOn ((output p s).h r) (Iio 0) := by
  simp only [output]
  cases h : s.internal r with
  | none => exact continuousOn_const
  | some k =>
    have hm : 0 < p.m := Action.mu_pos p.principal
    have hfree := BD.Schlafli.free (hs r k h) hm.ne'
    exact fun t ht => (hfree.d t ht).continuousAt.continuousWithinAt

lemma ready (p : Model) (L : Layout n) (s : Spec n) (hs : s.Regular)
    (w : Cutoffs) (a : Signs n) :
    ContinuousOn (reading L (output p s) a) (box w n) := by
  have ev (i : Fin n) : ContinuousOn (fun t : Times n => t i) (box w n) :=
    (continuous_apply i).continuousOn
  have neg (i : Fin n) : MapsTo (fun t : Times n => t i) (box w n) (Iio 0) :=
    fun t ht => (Dyson.conformal w).negative _ (ht i (mem_univ i))
  have hv : ContinuousOn (vertexProduct (output p s) a) (box w n) :=
    continuousOn_finsetProd (f := fun i (t : Times n) => phase (a i) * factor p (t i) (s.V i))
      Finset.univ fun i _ => continuousOn_const.mul ((continuous_factor p (s.V i)).comp (ev i) (neg i))
  have hb (e : Bond n) : ContinuousOn (fun t => bond (output p s) a t e) (box w n) := by
    cases e with
    | leg j i => exact (leg_cont (s.k j) (s.dot j) (a i)).continuousOn.comp (ev i) (neg i)
    | link r i j =>
      exact ((Dyson.conformal w).line_continuous (line_cont p s hs r) (a i) (a j)).comp
        ((ev i).prodMk (ev j)) (fun _ ht => ⟨ht i (mem_univ _),ht j (mem_univ _)⟩)
  exact hv.mul (continuousOn_list_sum
    (f := fun G (t : Times n) => (G.map (bond (output p s) a t)).prod)
    L.target fun G _ => continuousOn_list_prod
      (f := fun e (t : Times n) => bond (output p s) a t e) G fun e _ => hb e)

/-- Even before cancellations, every term of the Dyson expansion is integrable. -/
def ExistsTerms (μ : Measure ℝ) (L : Layout n) (d : Weights n) :=
  (Expansion.bosonic wickRule).IntegrableTerms 0 (d.basis L) L.ext
    (fun _ => d.kernel) (base μ n) id

theorem integrable_entries {L : Layout n} (hl : L.Valid) (p : Model) (s : Spec n)
    (hs : s.Regular) (w : Cutoffs) : ExistsTerms (window w) L (output p s) := by
  intro u b
  change Integrable (entry L (output p s) u b) _
  by_cases hu : Function.Injective u
  · let e := Equiv.ofBijective u (Finite.injective_iff_bijective.mp hu)
    let a : Signs n := fun i => (b (e.symm i)).isForward
    have hh : entry L (output p s) u b = fun t => reading L (output p s) a (t ∘ e.symm) := by
      funext t
      have he := entry_ok hl (output p s) e a (t ∘ e.symm)
      have hb : (fun i => Branch.mk (a (e i))) = b := by funext i; simp [a]
      rw [hb,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] at he
      exact he
    rw [hh]
    exact on_box ((ready p L s hs w a).comp
      (continuous_pi (fun i => continuous_apply (e.symm i))).continuousOn
      (fun _ ht i _ => ht (e.symm i) (mem_univ _)))
  · simp only [show entry L (output p s) u b = fun _ => 0 from
      funext (entry_empty hl (output p s) hu b)]
    exact integrable_zero _ _ _

/-- The explicit SK expression F is checked pointwise on every branch,
and both its integrability and its equality to the action expansion follow. -/
structure Checked (w : Cutoffs) (L : Layout n) (d : Weights n)
    (F : Signs n → Times n → ℂ) : Prop where
  each : ∀ (π : Equiv.Perm (Fin n)) (a : Signs n) (t : Times n),
    entry L d π (fun i => ⟨a (π i)⟩) (t ∘ π) = F a t
  entries : ExistsTerms (window w) L d
  terms : ∀ a, Integrable (F a) (base (window w) n)
  equality : dyson (window w) L d = sk (window w) F

theorem verify {p : Model} {g : Action.Grad} {pot f v : Wave} (h : EOM p g pot f v)
    (w : Cutoffs) {L : Layout n} (hl : L.Valid) (s : Spec n) (hs : s.Regular)
    (F : Signs n → Times n → ℂ) (hF : ∀ a t, reading L (output p s) a t = F a t) :
    Checked w L (input p (f 0) s) F := by
  rw [fromEOM h, ← show reading L (output p s) = F from funext fun a => funext (hF a)]
  exact ⟨entry_ok hl _,integrable_entries hl p s hs w,fun a => on_box (ready p L s hs w a),order_to_sk _ hl _⟩
end MWZ.Window
