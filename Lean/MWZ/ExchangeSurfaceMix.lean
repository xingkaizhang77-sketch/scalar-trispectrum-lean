module
public import MWZ.ExchangeSurfaceMixParts

/-! The finite-window adjusted line minus its actual charged solution
factors into homogeneous modes. Past and future coefficients depend on
their respective endpoints alone. -/
open Complex Filter Asymptotics MeasureTheory Set Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSurfaceMix
open MWZ.Window MWZ.External MWZ.ExchangeBox MWZ.Attach
variable {p : Model} {P : Bool → Wave} {r m : ℝ}

lemma independent_signed (hp : Physical p P) (ha : p.α ≠ 0)
    (V : Vacuum r m) (eq : V.u = BD.Schlafli.mode r m) (hv : m^2=p.m^2) (a : Bool)
    {x : ℝ} (hx : x < 0) :
    Tendsto (fun z => lineMix p V z a x) SoftRetarded.endFilter
      (𝓝 (conj (SoftRetarded.rescale r p.l (P (!a)) x))) := by
  have hr := V.pos
  let i := Triad.ray r
  have hi : mag i = r := Triad.radial hr
  have h : 0 < mag i := by rw [hi]; exact hr
  let W := fun j b y => pref p * (weight p i j b y * link p i a b x y)
  have t := (hard_read hp ha h hx (a:=a) (A:=1) (W:=W)
    (fun _ _ _ _ => by simp only [one_mul,W])).2.2.1.div_const (pref p)
  have n : pref p ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr ha) (ofReal_ne_zero.mpr p.scale_pos.ne')
  have cp : conj (pref p) = pref p := by simp [pref]
  rw [one_mul,(line_limit hp h a hx).2,hi,map_mul,cp,mul_div_cancel_left₀ _ n] at t
  apply t.congr'
  filter_upwards [Attach.ends'.1.eventually (eventually_le_atBot x),
    Attach.ends'.2.eventually (Ioo_mem_nhdsLT hx)] with z hz hb
  rw [mix_eq V ha hv hi eq (W:=W) (A:=pref p) (a:=a) (x:=x) (fun _ _ _ _ => rfl)
    ⟨hz,hb.1.le⟩,mul_div_cancel_left₀ _ n]

lemma independent (hp : Physical p P) (ha : p.α ≠ 0) (hr : 0 < r) (a : Bool)
    {x : ℝ} (hx : x < 0) :
    let V := BD.Schlafli.vacuum hr (Action.mu_pos p.principal).ne'
    Tendsto (fun z => lineMix p V z a x) SoftRetarded.endFilter
      (𝓝 (conj (SoftRetarded.rescale r p.l (P (!a)) x))) :=
  independent_signed hp ha (BD.Schlafli.vacuum hr (Action.mu_pos p.principal).ne') rfl rfl a hx

lemma controlled (l : ℝ) (V : Vacuum r m) (hm : m ≠ 0) (c : ℂ) (a : Bool) :
    Early l (-I*2*r) (P1 l V c) ∧ Early l (I*2*r) (P2 l V c) ∧
      Late (D1 l V c a) ∧ Late (D2 l V c a) := by
  refine ⟨?_,?_,late_control l V.negative V.negData hm _,late_control l V.free V.posData hm _⟩
  · rw [show -I*2*r = -2*freq r (-1) by simp only [freq,ofReal_neg,ofReal_one];ring]
    exact early_control l V.negative V.negData hm V.pos (by norm_num) c
  · rw [show I*2*r = -2*freq r 1 by simp only [freq,ofReal_one];ring]
    exact early_control l V.free V.posData hm V.pos (by norm_num) (-c)

lemma difference_zero (l : ℝ) (V : Vacuum r m) (hm : m ≠ 0) (c : ℂ) (a : Bool) (x : ℝ) :
    Tendsto (fun z => difference l V c a z x) SoftRetarded.endFilter (𝓝 0) := by
  obtain ⟨f,g,d,e⟩ := controlled l V hm c a
  have h := tendsto_neg_atBot_atTop.comp Attach.ends'.1
  have y := (((f.zero.comp h).add (d.tends.comp Attach.ends'.2)).const_mul (V.u x)).add
    (((g.zero.comp h).add (e.tends.comp Attach.ends'.2)).const_mul (V.v x))
  simpa only [Function.comp_def,zero_add,mul_zero,difference] using y

theorem split_signed (hp : Physical p P) (ha : p.α ≠ 0)
    (V : Vacuum r m) (eq : V.u = BD.Schlafli.mode r m) (hv : m^2=p.m^2) (a : Bool) :
    ∃ F G D E : Wave, Early p.l (-I*2*r) F ∧ Early p.l (I*2*r) G ∧ Late D ∧ Late E ∧
      ∀ (w : Cutoffs) (x : ℝ), x < 0 →
        lineMix p V w a x - conj (SoftRetarded.rescale r p.l (P (!a)) x) =
          V.u x * (F (-w.a) + D w.b) + V.v x * (G (-w.a) + E w.b) := by
  let c := 1 - d p
  have hm := nz hv
  obtain ⟨f,g,d₁,d₂⟩ := controlled p.l V hm c a
  refine ⟨P1 p.l V c,P2 p.l V c,D1 p.l V c a,D2 p.l V c a,f,g,d₁,d₂,?_⟩
  intro w x hx
  have := SoftRetarded.path_limit.neBot
  have t := (independent_signed hp ha V eq hv a hx).const_sub (lineMix p V w a x)
  have e := (difference_zero p.l V hm c a x).const_sub (difference p.l V c a w x)
  rw [sub_zero] at e
  exact tendsto_nhds_unique t (e.congr (fun z => (finite p V a w z hx).symm))

theorem split (hp : Physical p P) (ha : p.α ≠ 0) (hr : 0 < r) (a : Bool) :
    let V := BD.Schlafli.vacuum hr (Action.mu_pos p.principal).ne'
    ∃ F G D E : Wave, Early p.l (-I*2*r) F ∧ Early p.l (I*2*r) G ∧ Late D ∧ Late E ∧
      ∀ (w : Cutoffs) (x : ℝ), x < 0 →
        lineMix p V w a x - conj (SoftRetarded.rescale r p.l (P (!a)) x) =
          V.u x * (F (-w.a) + D w.b) + V.v x * (G (-w.a) + E w.b) := by
  intro V
  exact split_signed hp ha V rfl rfl a

end MWZ.ExchangeSurfaceMix
