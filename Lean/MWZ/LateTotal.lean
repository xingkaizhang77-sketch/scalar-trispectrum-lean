module
public import MWZ.LateClasses
/-! Sum the actual 98 entries of Window.collapsed. On the physical
momentum-conserving slice all placements have the same exchanged scale. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Late
variable {L x y s m D d : ℝ}

variable {p : Model} {k : Mom} {U₀ V₀ W₀ : ℝ}
def allowed : Pick → Bool
  | .a _ _ | .b _ _ | .c _ _ false => true
  | _ => false

set_option maxHeartbeats 2000000 in
lemma routes : ∀ i ∈ collapsed,
    i.place ∈ plain ++ pairB ++ pairC ∧ allowed i.d = true := by decide +kernel

lemma permute {i : Item} (h : i.place ∈ plain ++ pairB ++ pairC) (j : HardBand d D k)
    (mom : k 0 + k 1 + (k 2 + k 3) = 0) (eq : mag (k 0+k 1) = s) :
    HardBand d D (i.reroute k) ∧ mag (i.reroute k 0 + i.reroute k 1) = s := by
  have z : mag (k 2 + k 3) = s := by
    rw [eq_neg_of_add_eq_zero_left ((add_comm _ _).trans mom),mag_flip,eq]
  rcases i with ⟨r,q,b⟩
  simp only [plain,pairB,pairC,List.nil_append,List.cons_append,List.mem_cons,
    List.not_mem_nil,or_false] at h
  constructor
  · intro n hn
    apply j
    change r.getD n n < 4
    interval_cases n <;> rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact eq | exact z | exact (congrArg mag (add_comm (k 1) (k 0))).trans eq

def substitute (w : Cutoffs) (p : Model) (s : ℝ) (k : Mom) (q : Bool) : Pick → ℂ
  | .a x y => segment w (weightA p k q x y) 0 1 (approxMode s p.m)
  | .b x y => segment w (weightB p k q x y) 0 1 (approxMode s p.m)
  | .c x y false => segment w (weightC p k q x y) 0 1 (approxMode s p.m)
  | other => other.start w p p.BG k q

def leadingOrders (S : List Item) (w : Cutoffs) (p : Model) (s : ℝ) (k : Mom) :=
  (S.map fun i => substitute w p s (i.reroute k) i.q i.d).sum

def throughCut (l : 0 < L) (F : Cutoffs → ℂ) (b : ℝ) :=
  if h : b < 0 then F (cut l h) else 0

structure EstimateAll (l : 0 < L) (s C : ℝ) (F : Cutoffs → ℂ) : Prop where
  uniform : ∀ b, ∀ hb : b < 0, ‖F (cut l hb)‖ ≤ C*s^2
  exists_limit : ∃ z, Tendsto (throughCut l F) future (𝓝 z) ∧ ‖z‖ ≤ C*s^2

lemma combine {F G : Cutoffs → ℂ} {l : 0 < L}
    (j : EstimateAll l s U₀ F) (v : EstimateAll l s V₀ G) :
    EstimateAll l s (U₀+V₀) (fun w => F w + G w) := by
  have b {x y : ℂ} (a : ‖x‖ ≤ U₀*s^2) (c : ‖y‖ ≤ V₀*s^2) : ‖x+y‖ ≤ (U₀+V₀)*s^2 := by
    rw [add_mul];exact (norm_add_le _ _).trans (add_le_add a c)
  obtain ⟨x,hx,u⟩ := j.exists_limit
  obtain ⟨y,hy,w⟩ := v.exists_limit
  refine ⟨fun e he => b (j.uniform e he) (v.uniform e he),x+y,(hx.add hy).congr' ?_,b u w⟩
  filter_upwards [self_mem_nhdsWithin] with a ha
  simp [throughCut,mem_Iio.mp ha]

lemma get {n : ℕ} {T : Layout n} {data : Spec n} {F : Signs n → Times n → ℂ}
    {i j : Fin n} {l : 0 < L} (e : ControlledError l p s U₀ T data F i j) (le : U₀ ≤ V₀) :
    EstimateAll l s V₀ (fun w => dyson (window w) T (input p p.BG data) -
      segment w F i j (approxMode s p.m)) := by
  have a := mul_le_mul_of_nonneg_right le (sq_nonneg s)
  refine ⟨?_,_,e.common,e.at_zero.trans a⟩
  intro b hb
  have v := e.bound b hb
  rw [difference,dite_eq_left hb] at v
  exact v.trans a

theorem entry {l : 0 < L} (h : Classes l p d D s U₀ V₀ W₀)
    (j : HardBand d D k) (mom : k 0 + k 1 + (k 2 + k 3) = 0) (eq : mag (k 0+k 1) = s)
    (i : Item) (hi : i ∈ collapsed) :
    EstimateAll l s (max U₀ (max V₀ W₀)) (fun w => i.d.start w p p.BG (i.reroute k) i.q -
      substitute w p s (i.reroute k) i.q i.d) := by
  obtain ⟨v,e⟩ := permute (routes i hi).1 j mom eq
  have r := (routes i hi).2
  cases z : i.d with
  | a x y => exact get (h.a _ v e i.q x y) (le_max_left _ _)
  | b x y => exact get (h.b _ v e i.q x y) ((le_max_left _ _).trans (le_max_right _ _))
  | c x y both =>
    cases both
    · exact get (h.c _ v e i.q x y) ((le_max_right _ _).trans (le_max_right _ _))
    · simp [z,allowed] at r
  | _ => simp [z,allowed] at r

theorem sum_entries {l : 0 < L} (h : Classes l p d D s U₀ V₀ W₀)
    (j : HardBand d D k) (mom : k 0 + k 1 + (k 2 + k 3) = 0) (eq : mag (k 0+k 1) = s)
    (S : List Item) (sub : S ⊆ collapsed) :
    EstimateAll l s (S.length*max U₀ (max V₀ W₀)) (fun w =>
      orders S w p p.BG k - leadingOrders S w p s k) := by
  induction S with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul,orders,leadingOrders,List.map_nil,
      List.sum_nil,sub_self]
    exact ⟨by simp,0,by
      rw [show throughCut l (fun _ => (0:ℂ)) = (fun _ => 0) by funext x;simp [throughCut]]
      exact tendsto_const_nhds,by simp⟩
  | cons i S ih =>
    have e := entry h j mom eq i (sub (List.mem_cons_self ..))
    have a := combine e (ih (fun _ u => sub (List.mem_cons_of_mem _ u)))
    have t (w : Cutoffs) : orders (i::S) w p p.BG k - leadingOrders (i::S) w p s k =
        i.d.start w p p.BG (i.reroute k) i.q - substitute w p s (i.reroute k) i.q i.d +
        (orders S w p p.BG k - leadingOrders S w p s k) := by
      simp only [orders,leadingOrders,List.map_cons,List.sum_cons]; ring
    simp only [t,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm]
    exact a

def residual (p : Model) (k : Mom) (s : ℝ) (w : Cutoffs) :=
  orders collapsed w p p.BG k - leadingOrders collapsed w p s k

theorem collapsed_internal (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (l : 0 < L) (hd : 0 < d) (hD : 0 < D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ k : Mom, HardBand d D k →
      k 0 + k 1 + (k 2 + k 3) = 0 → mag (k 0+k 1) = s →
      EstimateAll l s M (residual p k s) := by
  obtain ⟨U₀,V₀,W₀,hu,_,_,v⟩ := classes p g pot hg l hd hD
  refine ⟨98*max U₀ (max V₀ W₀),mul_nonneg (by norm_num) (le_max_of_le_left hu),?_⟩
  filter_upwards [v] with s e
  intro k j mom eq
  have a := sum_entries e j mom eq collapsed (by rfl)
  rw [sizes.1] at a
  exact_mod_cast a

/-- The future cutoff need not be independent of soft momentum. -/
theorem moving_cut (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (l : 0 < L) (hd : 0 < d) (hD : 0 < D) (K : ℝ → Mom) (b : ℝ → ℝ)
    (path : ∀ᶠ s in 𝓝[>] (0:ℝ), HardBand d D (K s) ∧
      K s 0+K s 1+(K s 2+K s 3) = 0 ∧ mag (K s 0+K s 1) = s ∧ b s < 0) :
    Tendsto (fun s => throughCut l (residual p (K s) s) (b s)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨M,_,v⟩ := collapsed_internal p g pot hg l hd hD
  have lim : Tendsto (fun s => M*s^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := (0:ℝ)))).pow 2)
  apply squeeze_zero_norm' _ lim
  filter_upwards [path,v] with s h e
  rw [throughCut,dite_eq_left h.2.2.2]
  exact (e _ h.1 h.2.1 h.2.2.1).uniform _ h.2.2.2
end MWZ.Window.Late
