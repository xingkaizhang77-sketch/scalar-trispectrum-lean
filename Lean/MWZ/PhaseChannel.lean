module
public import MWZ.PhaseTie
open Complex Filter Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Probe
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Moving MWZ.Angle
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {K : Mom}

lemma separated (hs : 0<s) (hd : 0<d) (B : HardBand d D K)
    (C : K 0+K 1+(K 2+K 3)=0) :
    leadingOrders collapsed w p s K = halves w p s K + timeOrder w p K := by
  simp only [leadingOrders,halves,timeOrder,← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro i hi
  obtain ⟨a,b⟩ := Late.routes i hi
  have v := (Late.permute (i:=i) a B C rfl).1
  rw [Split.item w p _ hs hd v _ b,join_eq w p _ hs hd v _ b]

def paired (s : ℝ) (K : Mom) (u q : Bool) (l r : Cutoffs) :=
  (amp s p.m true u * amp s p.m false u) *
    (part p (K 0) (K 1) q u l * part p (K 2) (K 3) (!q) u r)
def diagonal (s : ℝ) (K : Mom) (l r : Cutoffs) :=
  ∑ u : Bool, ∑ q : Bool, paired p s K u q l r

lemma rectangle (hs : 0<s) (h : ∀ i : ℕ, i < 4 → 0 < mag (K i)) (f : Bool) :
    sew (stub w p s) K f - sew (stub w p (shift p.m s)) K f =
    2 * diagonal p s K w w := by
  have hm : 0 < p.m := Action.mu_pos p.principal
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  have c := h 2 (by decide)
  have d := h 3 (by decide)
  have ht := shift_pos p.m hs
  rw [sew,sew,← Finset.sum_sub_distrib,diagonal,Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [actual w p a b q hs,actual w p c d (!q) hs,actual w p a b q ht,
    actual w p c d (!q) ht,difference hm hs]
  rfl

lemma same_window (hs : 0<s) (hd : 0<d) (B : HardBand d D K)
    (C : K 0+K 1+(K 2+K 3)=0) :
    leadingOrders collapsed w p s K - leadingOrders collapsed w p (shift p.m s) K =
      2 * diagonal p s K w w := by
  have a (i : ℕ) (j : i < 4) := hd.trans_le (B i j).1
  rw [separated w p hs hd B C,separated w p (shift_pos _ hs) hd B C,
    add_sub_add_right_eq_sub,collect_all,collect_all,tie_same w p hs a,
    add_sub_add_right_eq_sub,rectangle w p hs a]

def test (m s : ℝ) (f : ℝ → ℂ) :=
  (samples m s f - samples m (shift m s) f) / 2

def points (m s : ℝ) := locs m s ++ locs m (shift m s)

theorem channel (X : ℝ → Mom) (hs : 0<s) (hd : 0<d) (B : HardBand d D K)
    (C : K 0+K 1+(K 2+K 3)=0)
    (h : ∀ t ∈ points p.m s, Aligned (X t) K t) :
    test p.m s (fun t => leadingOrders collapsed w p t (X t)) =
    diagonal p s K w w := by
  rw [test,on_shell w p X K hs (fun _ ht => h _ (List.mem_append_left _ ht)),
    on_shell w p X K (shift_pos _ hs) (fun _ ht => h _ (List.mem_append_right _ ht)),
    same_window w p hs hd B C]
  ring
end MWZ.Probe
