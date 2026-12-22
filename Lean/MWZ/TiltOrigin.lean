module
public import MWZ.TiltTrees
/-! Locate the per-vertex regulated difference in the action-derived
tree expansion. Removing the switching on finite time windows is exact. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Tilt
open MWZ.Window MWZ.Window.Late
variable (p : Model) {s d D : ℝ} {k : Mom} (hd : 0<d) (hD : 0<D)
    (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (w : Cutoffs)

lemma identify {n : ℕ} {C : ℝ} {T : Layout n} {data : Spec n} {G : Split.Weight n}
    {i j : Fin n} (hs : 0<s) (u : Late.Regular G)
    (v : ControlledError (neg_pos.mpr w.ha) p s C T data G i j) :
    compare p s 0 G i j w =
      dyson (window w) T (input p p.BG data) - segment w G i j (approxMode s p.m) := by
  have t := v.at_cut w.b w.hb
  have z : cut (neg_pos.mpr w.ha) w.hb = w := by simp [Window.Late.cut]
  rw [difference,dite_eq_left w.hb,Late.restrict (neg_pos.mpr w.ha) w.hb,z] at t
  rw [compare,off,(Late.finite (m := p.m) (i := i) (j := j) hs
    (Action.mu_pos p.principal).ne' u w).2,t]

include hd hD hg pot in
lemma anchor (hs : 0<s) (band : HardBand d D k)
    (mom : k 0+k 1+(k 2+k 3)=0) (eq : mag (k 0+k 1)=s) :
    error p k s 0 w = Window.Late.residual p k s w := by
  obtain ⟨R⟩ := available p
  have h := R.all_classes g pot hg (neg_pos.mpr w.ha) hd hD hs
  have a (i : Item) (hi : i ∈ collapsed) :
      graph p (i.reroute k) (mode s p.m) 0 i.q w i.d -
      graph p (i.reroute k) (approxMode s p.m) 0 i.q w i.d =
      i.d.start w p p.BG (i.reroute k) i.q - substitute w p s (i.reroute k) i.q i.d := by
    obtain ⟨l,e⟩ := permute (routes i hi).1 band mom eq
    have r := (routes i hi).2
    cases z : i.d with
    | a x y =>
      exact identify p w hs (regA p _ i.q x y) (h.a _ l e i.q x y)
    | b x y =>
      exact identify p w hs (regB p _ i.q x y (hd.trans_le (l 3 (by decide)).1))
        (h.b _ l e i.q x y)
    | c x y both =>
      cases both
      · exact identify p w hs (regC p _ i.q x y (hd.trans_le (l 1 (by decide)).1)
          (hd.trans_le (l 3 (by decide)).1)) (h.c _ l e i.q x y)
      · simp [z,allowed] at r
    | _ => simp [z,allowed] at r
  suffices ∀ S : List Item, S ⊆ collapsed →
      channel p k (mode s p.m) 0 S w - channel p k (approxMode s p.m) 0 S w =
      orders S w p p.BG k - leadingOrders S w p s k from this collapsed (by rfl)
  intro S sub
  induction S with
  | nil => simp [channel,orders,leadingOrders]
  | cons i S ih =>
    simp only [channel,orders,leadingOrders,List.map_cons,List.sum_cons,add_sub_add_comm]
    exact congrArg₂ (· + ·) (a i (sub (List.mem_cons_self ..)))
      (ih fun _ v => sub (List.mem_cons_of_mem _ v))

include hd hD hg pot in
theorem action (X : MWZ.Late.Legs) (hs : 0<s)
    (b : HardBand d D (Link.mom X.p X.q X.r X.s)) (m : mag (X.p+X.q) = s) :
    error p (Link.mom X.p X.q X.r X.s) s 0 w = Link.dyson4 w p p.BG X - Link.replaced p X s w := by
  obtain ⟨_,_,_,f,v,h,_,_,_⟩ := from_action p g pot hg
  have cons : X.p+X.q+(X.r+X.s) = 0 := by rw [← add_assoc]; exact X.conservation
  rw [Link.difference_full h]
  exact anchor p hd hD g pot hg w hs b cons m
end MWZ.Tilt
