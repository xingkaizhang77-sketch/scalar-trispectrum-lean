module
public import MWZ.ExchangeBoxConserving
public import MWZ.LineCharge
public import MWZ.AttachShift

/-! The second mixed leg at fixed momentum. The two hard-line time
endpoints are removed before any soft projection. The original and
shifted representations have the same limit as the charge-reversed
physical solution at the actual magnitude of the line. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeBox
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Attach Clock.Bulk.SoftRetarded
variable {p : Model} {P : Bool → Wave} {i : Vec} {a : Bool} {x : ℝ}
  {W : Bool → Bool → Wave} {A : ℂ}

def rawLimit (p : Model) (i : Vec) (a : Bool) (x : ℝ) :=
  limUnder endFilter (fun w => lineAt w p i true a x)

theorem line_limit (hp : Physical p P) (hi : 0<mag i) (a : Bool) (hx : x<0) :
    Tendsto (fun w => lineAt w p i true a x) endFilter (𝓝 (rawLimit p i a x)) ∧
    rawLimit p i a x = conj (pref p * rescale (mag i) p.l (P (!a)) x) := by
  have := path_limit.neBot
  have h := continuous_star.continuousAt.tendsto.comp (hp.actual i hi (!a) x hx)
  have g : Tendsto (fun w => lineAt w p i true a x) endFilter
      (𝓝 (conj (pref p * rescale (mag i) p.l (P (!a)) x))) := by
    apply h.congr
    intro w
    exact (line_flip p i (!a) false x w).trans (by simp)
  exact ⟨by unfold rawLimit;rw [g.limUnder_eq];exact g,g.limUnder_eq⟩

def HardRead (p : Model) (i : Vec) (a : Bool) (x : ℝ) (W : Bool → Bool → Wave)
    (A : ℂ) : Prop :=
  (∀ w, rawHard w W true = A * lineAt w p i true a x) ∧
  Tendsto (fun w => rawHard w W true) endFilter (𝓝 (A * rawLimit p i a x)) ∧
  Tendsto (fun w => adjusted p w W) endFilter (𝓝 (A * rawLimit p i a x)) ∧
  ∀ w : Cutoffs, x ∈ Icc w.a w.b → ∀ hi : 0<mag i,
    adjusted p w W = A * pref p * lineMix p (Window.Split.vacuumAt p hi) w a x

lemma hard_read (hp : Physical p P) (ha : p.α ≠ 0) (hi : 0<mag i) (hx : x<0)
    (h : ∀ j b y, y<0 → W j b y = A * pref p * (weight p i j b y * link p i a b x y)) :
    HardRead p i a x W A := by
  have n := ofReal_ne_zero.mpr ha
  have l := ofReal_ne_zero.mpr p.scale_pos.ne'
  have r (w) : rawHard w W true = A * lineAt w p i true a x := by
    simp only [rawHard,integrate,Fintype.sum_bool,Attach.both,ite_true,lineAt,rawIntegral,mul_add A,
      ← integral_const_mul]
    congr 1 <;> apply integral_congr_ae <;>
      filter_upwards [(Dyson.conformal w).support] with y hy
    all_goals
      have t := (Dyson.conformal w).negative y hy
      simp only [h _ _ y t,Attach.weight,rawVertex,pref,link]
      field_simp
  have d₁ := (line_limit hp hi a hx).1.const_mul A
  have d₂ : Tendsto (fun w => rawHard w W true) endFilter (𝓝 (A * rawLimit p i a x)) :=
    d₁.congr fun w => (r w).symm
  refine ⟨r,d₂,?_,fun w hw hj => mix_eq (Window.Split.vacuumAt p hj) ha rfl rfl rfl h hw⟩
  let V := Window.Split.vacuumAt p hi
  obtain ⟨z,m⟩ := mix_limit V ha rfl hx a
  have u : Tendsto (fun w => rawHard w W true - (1-Attach.d p)*rawHard w W false)
      endFilter (𝓝 (A * pref p * z)) := by
    have f := (m.const_mul (A * pref p)).add_const (A * pref p * z)
    rw [mul_zero,zero_add] at f
    apply f.congr'
    filter_upwards [ends'.1.eventually (eventually_le_atBot x),
      ends'.2.eventually (Ioo_mem_nhdsLT hx)] with w lo hi'
    have hw : x ∈ Icc w.a w.b := ⟨lo,hi'.1.le⟩
    rw [finite_mix (p:=p) rfl rfl V rfl ha h hw true,finite_mix (p:=p) rfl rfl V rfl ha h hw false]
    ring
  have := path_limit.neBot
  have g := (d₂.sub u).add_const (A * pref p * z)
  rw [sub_add_cancel] at g
  apply g.congr
  intro w
  rw [adjusted,u.limUnder_eq]
  ring
end MWZ.ExchangeBox
