module
public import MWZ.ExchangeCarrierVertex

/-! Pointwise bridge for both distinct contractions of graph (c).
The two inner branch integrals run over the same window. Its endpoints
are removed while the soft momentum and both outer times are fixed. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeSurface
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeBox MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {K : Mom} {B : ℂ} {q : ℝ} {X : ℝ → Mom}

def innerC (p : Model) (B : ℂ) (K : Mom) (q : ℝ) (s a : Bool) (x y : ℝ) (w : Cutoffs) :=
  ∑ b : Bool, Attach.rawHard w (fun j d z =>
    if s then Boxes.cPath p B K j ![b,a,d] ![y,x,z] q
    else Boxes.second p B K j ![a,b,d] ![x,y,z] q) true

def CEquals (p : Model) (B : ℂ) (X : ℝ → Mom) : Prop :=
  ∀ᶠ q in pos0, ∀ s a x y, x<0 → y<0 →
    Tendsto (innerC p B (X q) q s a x y) SoftRetarded.endFilter
      (𝓝 (cWick p (X q) q s a x y))

lemma innerC_at (k : InnerAt p B K q) (s a : Bool) {x y : ℝ} (hx : x<0) (hy : y<0) :
    Tendsto (innerC p B K q s a x y) SoftRetarded.endFilter
      (𝓝 (cWick p K q s a x y)) := by
  unfold innerC cWick
  apply tendsto_finsetSum
  intro b _
  cases s
  · simp only [Bool.false_eq_true,ite_false]
    rw [mul_right_comm]
    exact (k.2 a b x y hx hy).2.2.1
  · simp only [ite_true]
    rw [mul_right_comm]
    exact (k.2 b a y x hy hx).1.2.1

theorem cEquals {r t u : ℝ} {g : Action.Grad} {pot f u₀ : Wave}
    (h : EOM p g pot f u₀) (hp : Physical p P) (ha : p.α ≠ 0)
    (sh : Attach.Shape K r t u) (m : PhysicalPath X K) : CEquals p (f 0) X := by
  obtain ⟨_,_,j⟩ := controls sh m.1
  filter_upwards [j,self_mem_nhdsWithin] with q b hq
  have z := innerAt h hp ha hq b.link (b.lo.trans_le b.y.1) (b.lo.trans_le b.z.1) b.moved
  exact fun s a _ _ hx hy => innerC_at z s a hx hy

end MWZ.ExchangeSurface
