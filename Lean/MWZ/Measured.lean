module
public import MWZ.FiniteContourLine
public import Clock.PhysicalHard

/-! The three cyclic assignments in (B.14). Their signed Dyson integrals
share both physical time cutoffs and a single past-endpoint average. -/
open Complex Clock Clock.Bulk Clock.InIn Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Dyson

def hardMomenta (r t u : ℝ) : ℕ → ℝ
  | 0 => r
  | 1 => t
  | _ => u

def measuredLine (l m r t u : ℝ) : InIn.Reg :=
  if h : 0 < r ∧ 0 < t ∧ 0 < u ∧ m ≠ 0 then
    let k := hardMomenta r t u
    let v := fun {x : ℝ} (hx : 0 < x) => BD.Schlafli.vacuum hx (neg_ne_zero.mpr h.2.2.2)
    SK.observation fun w =>
      hardMix w (v h.1) l k 0 1 2 + hardMix w (v h.2.1) l k 1 2 0 +
        hardMix w (v h.2.2.1) l k 2 0 1
  else fun _ _ => 0

private lemma ordered_obs {F G : Cutoffs → ℂ} {a : ℝ} (ha : 0 < a) (hs : a < 1)
    (h : ∀ w : Cutoffs, w.a ≤ w.b → F w = G w) (e : ℝ) :
    SK.observation F e a = SK.observation G e a := by
  have b : a ≤ a⁻¹ := hs.le.trans ((one_le_inv₀ ha).mpr hs.le)
  have k (t : ℝ) (ht : a ≤ t) : SK.sampleAt F a t = SK.sampleAt G a t := by
    simp only [SK.sampleAt,dite_eq_left (And.intro ha (ha.trans_le ht))]
    exact h ⟨-t,-a,neg_lt_zero.mpr (ha.trans_le ht),neg_lt_zero.mpr ha⟩ (neg_le_neg ht)
  unfold SK.observation InIn.average
  rw [k _ b]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le b] at ht
  exact congrArg (weightAt e t * ·) (k _ ht.1)

private lemma add_obs {F G : Cutoffs → ℂ} {e a : ℝ} (he : 0 < e) (ha : 0 < a)
    (hs : a < 1) (hf : SK.Regular F) (hg : SK.Regular G) :
    SK.Regular (fun c => F c+G c) ∧
    SK.observation (fun c => F c+G c) e a = SK.observation F e a + SK.observation G e a := by
  constructor
  · intro ε b hε hb h
    have eq (x : ℝ) : SK.sampleAt (fun c => F c+G c) b x =
        SK.sampleAt F b x + SK.sampleAt G b x := by
      unfold SK.sampleAt
      split <;> simp
    simp only [eq,mul_add]
    exact (hf _ _ hε hb h).add (hg _ _ hε hb h)
  · simpa only [one_mul] using (SK.obs_combine he ha hs hf hg 1 1).symm

variable {l m r t u : ℝ}

/-- The normalized, regulated Physlib sum is the same function as the
three ordered Green integrations on the physical regulator range. -/
theorem measuredLine_eq {e a : ℝ} (hr : 0 < r) (ht : 0 < t) (hu : 0 < u)
    (hm : m ≠ 0) (he : 0 < e) (ha : 0 < a) (hs : a < 1) :
    measuredLine l m r t u e a = SK.triangleLine l m r t u e a := by
  let k := hardMomenta r t u
  let V := fun {x : ℝ} (hx : 0 < x) => BD.Schlafli.vacuum hx (neg_ne_zero.mpr hm)
  have R := SK.regular_integral l t u (V hr).kernel
  have T := SK.regular_integral l u r (V ht).kernel
  have U := SK.regular_integral l r t (V hu).kernel
  obtain ⟨RT,hRT⟩ := add_obs he ha hs R T
  simp only [measuredLine,dite_eq_left (And.intro hr (And.intro ht (And.intro hu hm))),
    SK.triangleLine,SK.mixedLine,dite_eq_left (And.intro hr hm),dite_eq_left (And.intro ht hm),
    dite_eq_left (And.intro hu hm)]
  rw [← hRT,← (add_obs he ha hs RT U).2]
  refine ordered_obs ha hs ?_ e
  intro w hw
  have leg0 : k 0 = r := rfl
  have leg1 : k 1 = t := rfl
  have leg2 : k 2 = u := rfl
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (hardMix_eq w (V hr) l k hw leg0 (j := 1) (d := 2) ht hu)
    (hardMix_eq w (V ht) l k hw leg1 (j := 2) (d := 0) hu hr))
    (hardMix_eq w (V hu) l k hw leg2 (j := 0) (d := 1) hr ht)

theorem measuredLine_eval {z : ℂ} (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hm : m ≠ 0)
    (h : Evaluates (SK.triangleLine l m r t u) z) : Evaluates (measuredLine l m r t u) z := by
  obtain ⟨f,hf,g⟩ := h
  refine ⟨f,fun e he => (hf e he).congr' ?_,g⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with a ha hs using (measuredLine_eq hr ht hu hm he ha hs).symm

end MWZ.Dyson
