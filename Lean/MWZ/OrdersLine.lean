module
public import MWZ.OrdersTwo
public import MWZ.ExchangeBoxInner
public import MWZ.TiltGlobal

/-! Lines without an independent Abel switch. All sectors keep the value
of each fixed exterior time and the original two physical SK branches. -/
open Complex Filter MeasureTheory Set Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum MWZ.Triad MWZ.Window MWZ.External SoftRetarded
abbrev Ribbon (F : Cutoffs → ℂ) (z : ℂ) := Ends (Tilt.sampled F) z

lemma to_window {F : Cutoffs → ℂ} {z : ℂ} (l : Tendsto F endFilter (𝓝 z)) :
    Tendsto (Tilt.sampled F) Tilt.ends (𝓝 z) := by
  let C : ℝ × ℝ → Cutoffs := fun p =>
    if h : p.1 < 0 ∧ p.2 < 0 then ⟨p.1,p.2,h.1,h.2⟩ else SoftRetarded.path 0
  have u : Tendsto C Tilt.ends endFilter := by
    apply tendsto_inf.mpr
    constructor
    · apply tendsto_comap_iff.mpr
      apply (show Tendsto Prod.fst Tilt.ends atBot from tendsto_fst).congr'
      filter_upwards [Tilt.allowed_ends] with w h
      simp [C,h]
    · apply tendsto_comap_iff.mpr
      apply (show Tendsto Prod.snd Tilt.ends future from tendsto_snd).congr'
      filter_upwards [Tilt.allowed_ends] with w h
      simp [C,h]
  apply (l.comp u).congr'
  filter_upwards [Tilt.allowed_ends] with w h
  simp [C,h,Tilt.sampled]

def Separate (F : Cutoffs → ℂ) (x : ℝ) := ∃ A B : Wave,
  ∀ w : Cutoffs, x ∈ Icc w.a w.b → F w = A w.a + B w.b

lemma Separate.scale {F : Cutoffs → ℂ} {x : ℝ} (h : Separate F x) (c : ℂ) :
    Separate (fun w => c*F w) x := by
  obtain ⟨a,b,v⟩ := h
  exact ⟨fun t => c*a t,fun t => c*b t,fun w e => by dsimp only; rw [v w e,mul_add]⟩

lemma Separate.add {F G : Cutoffs → ℂ} {x : ℝ} (h : Separate F x) (k : Separate G x) :
    Separate (fun w => F w + G w) x := by
  obtain ⟨a,b,v⟩ := h
  obtain ⟨c,d,k⟩ := k
  exact ⟨fun t => a t+c t,fun t => b t+d t,fun w e => by dsimp only; rw [v w e,k w e];abel⟩

lemma Separate.flip {F : Cutoffs → ℂ} {x : ℝ} (h : Separate F x) :
    Separate (fun w => conj (F w)) x := by
  obtain ⟨a,b,v⟩ := h
  exact ⟨fun t => conj (a t),fun t => conj (b t),fun w e => by dsimp only; rw [v w e,map_add]⟩

lemma Separate.complete {F : Cutoffs → ℂ} {x : ℝ} {z : ℂ} (h : Separate F x) (hx : x<0)
    (t : Tendsto F endFilter (𝓝 z)) : Ribbon F z := by
  obtain ⟨A,B,j⟩ := h
  have u := to_window t
  have a : ∀ᶠ r in future, r ∈ Ioo x 0 := Ioo_mem_nhdsLT hx
  have b : ∀ᶠ T in atBot, T ∈ Iio x := eventually_lt_atBot _
  have c (T r : ℝ) (ht : T ∈ Iio x) (hr : r∈Ioo x 0) :
      Tilt.sampled F (T,r) = A T + B r := by
    rw [Tilt.sampled,dite_eq_left ⟨(mem_Iio.mp ht).trans hx,hr.2⟩]
    exact j _ ⟨(mem_Iio.mp ht).le,hr.1.le⟩
  refine ⟨u,?_,?_⟩
  · filter_upwards [a] with r hr
    obtain ⟨_,k⟩ := exists_of_joint (u.comp (tendsto_snd.prodMk tendsto_fst))
      (f:=fun T => Tilt.sampled F (T,r)) b (a.mono fun y hy l hl m hm => by
        simp only [Function.comp_apply,c _ _ hl hr,c _ _ hm hr,c _ _ hl hy,c _ _ hm hy,add_sub_add_right_eq_sub])
    rw [past,k.limUnder_eq];exact k
  filter_upwards [b] with T hT
  obtain ⟨_,k⟩ := exists_of_joint u (f:=fun r => Tilt.sampled F (T,r)) a
    (b.mono fun y hy l hl m hm => by
      rw [c _ _ hT hl,c _ _ hT hm,c _ _ hy hl,c _ _ hy hm];abel)
  rw [late,k.limUnder_eq];exact k

variable {p : Model} {P : Bool → Wave} {i : Vec} {x : ℝ}

lemma separate_line (hi : 0<mag i) (p : Model) (a : Bool) :
    Separate (fun w => lineAt w p i false a x) x := by
  let L := (Split.vacuumAt p hi).kernel
  let F := External.both p (mag i) true
  let G := External.both p (mag i) false
  have h (w : Cutoffs) (u : Wave) (b : Bool) (hx : x<0) (hu : Bulk.Reg u) :
      (∫ t in w.a..w.b, density u (External.both p (mag i) b) t) =
        (∫ t in w.a..x, density u (External.both p (mag i) b) t) +
        (∫ t in x..w.b, density u (External.both p (mag i) b) t) := by
    have r : Bulk.Reg (density u (External.both p (mag i) b)) :=
      (hu.mul (source_reg _ _ _ _)).div (continuous_ofReal.pow 4).continuousOn
        (fun _ ht => pow_ne_zero 4 (ofReal_ne_zero.mpr (mem_Iio.mp ht).ne))
    exact (intervalIntegral.integral_add_adjacent_intervals
      (r.mono (negInterval w.ha hx)).intervalIntegrable
      (r.mono (negInterval hx w.hb)).intervalIntegrable).symm
  let A : Wave := fun T => pref p * (L.u x * (∫ t in T..x, density L.v F t) -
    L.v x * (∫ t in T..x, density L.u G t))
  let B : Wave := fun r =>
    if a then pref p * L.v x * ((∫ t in x..r, density L.u F t) - ∫ t in x..r, density L.u G t)
    else pref p * L.u x * ((∫ t in x..r, density L.v F t) - ∫ t in x..r, density L.v G t)
  refine ⟨A,B,fun w v => ?_⟩
  have hx := v.2.trans_lt w.hb
  dsimp only
  rw [External.ordered w p hi a v]
  change pref p * (if a then SoftRetarded.plus L w.a w.b F G x
    else SoftRetarded.minus L w.a w.b F G x) = _
  cases a
  · simp only [Bool.false_eq_true,ite_false,SoftRetarded.minus,A,B]
    unfold F G
    rw [h w L.v true hx (fun t ht => (L.hv.1 t ht).continuousAt.continuousWithinAt)]
    ring
  · simp only [ite_true,SoftRetarded.plus,A,B]
    unfold F G
    rw [h w L.u false hx (fun t ht => (L.hu.1 t ht).continuousAt.continuousWithinAt)]
    ring

theorem line (hp : Physical p P) (hi : 0<mag i) (q a : Bool) (hx : x<0) :
    Ribbon (fun w => lineAt w p i q a x)
      (limUnder endFilter (fun w => lineAt w p i q a x)) := by
  have := path_limit.neBot
  cases q
  · have l := hp.actual i hi a x hx
    rw [l.limUnder_eq]
    exact (separate_line hi _ _).complete hx l
  have v := (ExchangeBox.line_limit hp hi a hx).1
  apply Separate.complete _ hx v
  have o : (fun w => lineAt w p i true a x) = (fun w => conj (lineAt w p i false (!a) x)) := by
    funext w
    simpa using (line_flip p i (!a) false x w).symm
  rw [o]
  exact (separate_line hi p (!a)).flip

end MWZ.Orders
