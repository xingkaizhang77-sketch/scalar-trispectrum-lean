module
public import MWZ.CommonBCInner
/-! Common upper cutoff for the SK sum with a second hard mixing
inside the charged vertex. Retain both inner SK corrections until after
the charged convolution and the outer integration. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

variable {F G : Bool → Wave} {e : ℝ} {W : Wave} {j : Vec} {C Z Y : ℂ}

structure Valid (p : Model) (k : ℝ) (a : Bool) (b : ℝ) (F : Bool → Wave)
    (x : ℝ) (Z : ℂ) : Prop where
  int : ∀ e : ℝ, 0<e → IntegrableOn (part p k a x F e) (Iic b)
  limit : Tendsto (cut p k a b F x) pos0 (𝓝 Z)

lemma Valid.ordinary (h : Valid p k a b F x Z) (he : 0<e) :
    Tendsto (fun T => ∫ y in T..b, part p k a x F e y) atBot (𝓝 (cut p k a b F x e)) :=
  intervalIntegral_tendsto_integral_Iic _ (h.int e he) tendsto_id

lemma Valid.congr (h : Valid p k a b F x Z) (d : ∀ a y, y≤b → F a y=G a y) :
    Valid p k a b G x Z := by
  have l e : part p k a x F e =ᵐ[volume.restrict (Iic b)] part p k a x G e := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    simp only [part,ExchangeCharged.vertex,d true y hy,d false y hy,Fintype.sum_bool]
  exact ⟨fun e he => (h.int e he).congr (l e),h.limit.congr (fun e => integral_congr_ae (l e))⟩

lemma Valid.sub (h : Valid p k a b F x Z) (j : Valid p k a b G x Y) (C : ℂ) :
    Valid p k a b (fun d y => F d y - C * G d y) x (Z-C*Y) := by
  let D := fun d y => F d y - C * G d y
  have m e : part p k a x D e = fun y => part p k a x F e y - C * part p k a x G e y := by
    funext y
    simp only [part,D,ExchangeCharged.vertex,Fintype.sum_bool]
    ring
  refine ⟨fun e he => ?_,?_⟩
  · rw [m]
    exact (h.int e he).sub ((j.int e he).const_mul _)
  apply (h.limit.sub (j.limit.const_mul C)).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [cut,cut,cut,m,integral_sub (h.int e he) ((j.int e he).const_mul _),integral_const_mul]

lemma Solved.applied (h : Solved p k a F) (hx : x≤b) (hb : b<0) :
    Valid p k a b F x (limited p k a b F x) :=
  ⟨fun _ he => h.int hx hb he,h.valid hx hb⟩

def sourceAt (p : Model) (c : Bool) (k t : ℝ) (i : Vec) (b : ℝ) (d : Bool) : Wave :=
  if c then fun y => vel (Dyson.leg t d).v y * reversedAt p i d b y
  else Attach.sourceB p k t (mag i) d

def loss (p : Model) (i : Vec) (d : Bool) (b : ℝ) := conj (tail p (mag i) (!d) b)

lemma loss_zero (p : Model) (hi : 0<mag i) (d : Bool) :
    Tendsto (loss p i d) future (𝓝 0) := by
  have h : Tendsto (loss p i d) future (𝓝 (conj (0:ℂ))) :=
    continuous_star.continuousAt.tendsto.comp (basic_zero p hi (!d))
  simpa using h

lemma actual_source (hp : Physical p P) (hi : 0<mag i) (d : Bool) (hy : x≤b) (hb : b<0) :
    source p true k t i d x - loss p i true b * extra p t i true d x
      - loss p i false b * extra p t i false d x = sourceAt p true k t i b d x := by
  cases d <;> simp only [ExchangeCharged.source,loss,extra,sourceAt,↓reduceIte,Bool.false_eq_true,Bool.true_eq_false,
    Bool.not_true,Bool.not_false,reversed_eq hp hi _ hy hb,miss,map_mul] <;> ring

/-- Both insertions are independent of the observation surface after
factoring out their scalar loss. -/
def value (p : Model) (c : Bool) (k t : ℝ) (i : Vec) (a : Bool) (b x : ℝ) :=
  let Z := limited p k a b (source p c k t i) x
  if c then Z - loss p i true b * limited p k a b (extra p t i true) x
    - loss p i false b * limited p k a b (extra p t i false) x
  else Z

structure Prepared (p : Model) (k t : ℝ) (i : Vec) (a : Bool) : Prop where
  main : ∀ c, Solved p k a (source p c k t i)
  side : ∀ d, Solved p k a (extra p t i d)

lemma Prepared.eval (m : Prepared p k t i a) (hp : Physical p P) (hi : 0<mag i)
    (c : Bool) (hx : x≤b) (hb : b<0) :
    Valid p k a b (sourceAt p c k t i b) x (value p c k t i a b x) := by
  cases c
  · exact (m.main false).applied hx hb
  apply ((((m.main true).applied hx hb).sub ((m.side true).applied hx hb) (loss p i true b)).sub
    ((m.side false).applied hx hb) (loss p i false b)).congr
  exact fun d _ hy => actual_source hp hi d hy hb

lemma Prepared.certified (m : Prepared p k t i a) (hp : Physical p P) (hi : 0<mag i)
    (c : Bool) (hx : x≤b) (hb : b<0) :
    Valid p k a b (sourceAt p c k t i b) x (limited p k a b (sourceAt p c k t i b) x) := by
  have h := m.eval hp hi c hx hb
  rw [limited,h.limit.limUnder_eq]
  exact h

theorem Prepared.stable (m : Prepared p k t i a) (c : Bool) (hk : 0<k) (w : Regular a W)
    (hp : Physical p P) (ha : p.α≠0) (hi : 0<mag i) (hj : 0<mag j) (he : 0<e) :
    Stable (fun b x => outer (fun t' => W t' * limited p k a b (sourceAt p c k t i b) t') e x *
      centeredAt p j a b x)
      (fun x => outer (fun t' => W t' * hard p k a (source p c k t i) t') e x *
        Triad.centered p a x (mag j)) := by
  cases c
  · exact (m.main false).stable hk w hp ha hj he
  have u := (m.main true).stable hk w hp ha hj he
  have l (d) := (m.side d).stable hk w hp ha hj he
  apply ((u.drop_sub (loss_zero p hi true) (l true)).drop_sub
    (loss_zero p hi false) (l false)).congr _ (fun _ _ => rfl)
  intro b hb x hx
  simp only [outer]
  rw [show limited p k a b (sourceAt p true k t i b) x = _ from
    (m.eval hp hi true hx hb).limit.limUnder_eq]
  simp only [value,↓reduceIte]
  ring

end MWZ.CommonBC
