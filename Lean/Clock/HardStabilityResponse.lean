module
public import Clock.HardStabilityApprox
/-! At fixed parameters the two regulated moments are determined by the
forcing, including its boundary contribution. The uniform limit of the
forcing suffices for the large-frequency response. -/
open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.Energy
open InIn

theorem stable_response {l m p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : p+q+r=1) (ht : 2*r < 1) (hm : 0 < m) (hl : m < l)
    (M Z : ℝ → ℝ → ℝ → Wave)
    (h : ∀ n : ℝ, 0 < n → Stable r (p+q) (fun e a => operator m r n (M n e a))
      (source (l-m) r n (pref (n*(l-m)) p q r)))
    (d : ∀ n : ℝ, 0 < n → ∀ e a : ℝ, 0 < e → 0 < a → a < 1 → ∀ x ∈ Icc r (p+q),
      HasDerivAt (M n e a) (-I*Z n e a x) x) :
    ∃ X W : Wave, (∀ n : ℝ, 0 < n → Evaluates (fun e a => M n e a (p+q)) (X n) ∧
      Evaluates (fun e a => Z n e a (p+q)) (W n)) ∧
    Tendsto (fun n : ℝ => n*(responseY p q (X n) (W n)/Q (n*l-n*m) r p q))
      atTop (𝓝 (-↑((1-r)/den l m r))) := by
  have ha : r < p+q := by linarith
  have hw := sub_pos.mpr hl
  have f (n : ℝ) (hn : 0 < n) := stable_endpoint hr ha (h n hn) (d n hn)
  choose! X W hX hW c k using f
  exact ⟨X,W,fun n hn => ⟨hX n hn,hW n hn⟩,endpoint_limit hp hq hr hs ht hm hl X W
    (closure_asymptotic hm hw hr ha.le hs _ _ (pref_limit hw hp hq hr).1
      ((eventually_gt_atTop 0).mono c)) k⟩
end Clock.Bulk.Energy
