module
public import MWZ.BDKernel
import all Clock.BDModeWindow
/-! Integrate the signed decomposition with the actual unmodified
hard lines, signs, vertices and all allowed routings of the finite tree. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Split
open MWZ.Window.Late
variable {s m K L d D : ℝ} {n : ℕ} {k : Mom} (w : Cutoffs)

lemma separate (hs : 0 < s) (hK : 0 < K) (hL : 0 < L) (flip : Bool)
    {F : Signs n → Times n → ℂ} (hf : MWZ.Window.Late.Regular F) (i j : Fin n) :
    segment w F i j (approxMode s m) =
      sk (window w) (fun a t => F a t * projected m s K L flip a t i j) +
      sk (window w) (fun a t => F a t * ordered m flip a t i j) := by
  have cont (i : Fin n) : ContinuousOn (fun t : Times n => approxMode s m (t i)) (box w n) :=
    (approx_cont m hs).comp (continuous_apply i).continuousOn
      (fun _ ht => (Dyson.conformal w).negative _ (ht i (mem_univ _)))
  simp only [segment,sk,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have i₁ := on_box ((hf w a).mul (line_reg (approx_cont m hs) a i j))
  have i₂ : Integrable (fun t => F a t * projected m s K L flip a t i j) (base (window w) n) := by
    apply on_box
    apply (hf w a).mul
    let g := approxMode s m
    let f (t : Times n) := propagator flip (a i) (a j) (g (t i)*conj (g (t j))) (conj (g (t i))*g (t j))
    have r : ContinuousOn f (box w n) := by
      have b := (cont i).mul (cont j).star
      have c := (cont i).star.mul (cont j)
      unfold f g
      cases flip <;> cases a i <;> cases a j <;> first | exact b | exact c
    apply r.congr
    intro t ht
    have h := expanded (m := m) (x := t i) (y := t j) hs hK hL ((Dyson.conformal w).negative _ (ht i (mem_univ _)))
      ((Dyson.conformal w).negative _ (ht j (mem_univ _)))
    change projected m s K L flip a t i j = f t
    rw [projected,h.1,h.2]
  change Integrable (fun t => F a t * Dline (approxMode s m) a t i j) _ at i₁
  rw [← sub_eq_iff_eq_add',← integral_sub i₁ i₂]
  apply integral_congr_ae
  filter_upwards [box_mem w] with t ht
  rw [line hs hK hL flip a t i j ((Dyson.conformal w).negative _ (ht i (mem_univ _)))
    ((Dyson.conformal w).negative _ (ht j (mem_univ _))),mul_add,add_sub_cancel_left]

def value (p : Model) (s : ℝ) (k : Mom) (q : Bool) (part : Bool) (d : Pick) :=
  let K := mag (k 0)+mag (k 1)
  let L := mag (k 2)+mag (k 3)
  let eval {n : ℕ} (F : Signs n → Times n → ℂ) (i j : Fin n) :=
    sk (window w) (fun a t => F a t * (if part then ordered p.m (decide (L < K)) a t i j
      else projected p.m s K L (decide (L < K)) a t i j))
  match d with
  | .a x y => eval (weightA p k q x y) 0 1
  | .b x y => eval (weightB p k q x y) 0 1
  | .c x y false => eval (weightC p k q x y) 0 1
  | _ => 0

theorem item (p : Model) (q : Bool) (hs : 0 < s) (hd : 0 < d)
    (hk : HardBand d D k) (i : Pick) (hi : allowed i = true) :
    substitute w p s k q i = value w p s k q false i + value w p 1 k q true i := by
  have h (n : ℕ) (hn : n < 4) := hd.trans_le (hk n hn).1
  have a := add_pos (h 0 (by decide)) (h 1 (by decide))
  have b := add_pos (h 2 (by decide)) (h 3 (by decide))
  cases i with
  | a x y => exact separate w hs a b _ (regA p k q x y) 0 1
  | b x y => exact separate w hs a b _ (regB p k q x y (h 3 (by decide))) 0 1
  | c x y z =>
    cases z
    · exact separate w hs a b _ (regC p k q x y (h 1 (by decide)) (h 3 (by decide))) 0 1
    · contradiction
  | _ => contradiction

def rectangular (p : Model) (s : ℝ) (k : Mom) :=
  (collapsed.map fun i => value w p s (i.reroute k) i.q false i.d).sum

/-- No soft scale in the commutator kernel. The external momenta may
still vary along a physical path, so the integral need not be constant. -/
def timeOrder (p : Model) (k : Mom) :=
  (collapsed.map fun i => value w p 1 (i.reroute k) i.q true i.d).sum

theorem all_orders (p : Model) (hs : 0 < s) (hd : 0 < d) (hk : HardBand d D k)
    (hm : k 0+k 1+(k 2+k 3)=0) (eq : mag (k 0+k 1)=s) :
    leadingOrders collapsed w p s k = rectangular w p s k + timeOrder w p k := by
  unfold leadingOrders rectangular timeOrder
  generalize he : collapsed = S
  have ok : S ⊆ collapsed := he ▸ List.Subset.refl _
  clear he
  induction S with
  | nil => simp
  | cons i S ih =>
    have j := routes i (ok (List.mem_cons_self ..))
    have a := (permute (i := i) j.1 hk hm eq).1
    simp only [List.map_cons,List.sum_cons,item w p i.q hs hd a i.d j.2,
      ih (fun _ u => ok (List.mem_cons_of_mem _ u))]
    ring
end MWZ.Window.Split
