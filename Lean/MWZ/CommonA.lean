module
public import MWZ.CommonOuterChange
public import MWZ.BDOrderADensity
public import MWZ.OrdersA
/-! The moving hard mixing on a general collapsed arm. The actual inner
SK contraction ends at the same negative time as the outer integration.
Its remaining contribution is integrable for either orientation. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonA
open MWZ.Window MWZ.Spectrum MWZ.External MWZ.ExchangeCharged MWZ.CommonBC
open MWZ.BDOrderA.Native (inner_agrees mixedFn has_line lineFn)
open MWZ.General (piece innerDone integrals)
open MWZ.CommonOuter (Change)
variable {p : Model} {P : Bool → Wave} {i j : Vec} {k v b x e : ℝ} {a q : Bool}

def now (F : Cutoffs → Wave) (b x : ℝ) :=
  limUnder atBot fun T => Tilt.sampled (fun w => F w x) (T,b)

def live (p : Model) (i j : Vec) (q a : Bool) (v e b x : ℝ) :=
  damping e (-x) * (-1/(x:ℂ))^4 * now (piece p i j q a v) b x

def defect (p : Model) (k : ℝ) (q a : Bool) (b : ℝ) :=
  if q then -I * conj (pref p * CommonBC.tail p k (!a) b)
  else pref p * CommonBC.tail p k a b

def kernel (p : Model) (i j : Vec) (a : Bool) (v e x : ℝ) :=
  damping e (-x) * (-1/(x:ℂ))^4 * (Split.outside p i a v x * rightMode p a (mag j) x)

lemma defect_zero (p : Model) (hk : 0<k) (q a : Bool) :
    Tendsto (defect p k q a) future (𝓝 0) := by
  cases q
  · simpa only [mul_zero] using! (basic_zero p hk a).const_mul (pref p)
  have r : Tendsto (fun b => conj (pref p * CommonBC.tail p k (!a) b))
      future (𝓝 (conj (pref p * 0))) :=
    continuous_star.continuousAt.tendsto.comp ((basic_zero p hk (!a)).const_mul (pref p))
  simpa only [mul_zero,map_zero] using! r.const_mul (-I)

lemma edge_mode (p : Model) (k : ℝ) (a : Bool) (x : ℝ) :
    conj (rightMode p (!a) k x) = -I * rightMode p a k x := by
  cases a <;> simp [rightMode,←mul_assoc,I_mul_I]

lemma line_at (hp : Physical p P) (hj : 0<mag j) (q a : Bool)
    (hx : x≤b) (hb : b<0) :
    Tendsto (fun T => Tilt.sampled (fun w => lineAt w p j q a x) (T,b)) atBot
      (𝓝 (lineFn p j q a x - defect p (mag j) q a b * rightMode p a (mag j) x)) := by
  have ht := hx.trans_lt hb
  have := SoftRetarded.path_limit.neBot
  cases q
  · rw [lineFn,(hp.actual j hj a x ht).limUnder_eq,defect,ite_eq_right Bool.false_ne_true,
      mul_right_comm (pref p) _ (rightMode p a (mag j) x),mul_assoc]
    exact at_b hp hj a hx hb
  have t := reversed_limit hp hj a hx hb
  rw [miss,map_mul,map_mul,edge_mode] at t
  rw [lineFn,(ExchangeBox.line_limit hp hj a ht).1.limUnder_eq,defect,ite_eq_left rfl,map_mul]
  convert t using 2
  ring

lemma early (hp : Physical p P) (hj : 0<mag j) (i : Vec) (q a : Bool) (v : ℝ)
    (hx : x≤b) (hb : b<0) :
    Tendsto (fun T => Tilt.sampled (fun w => piece p i j q a v w x) (T,b)) atBot
      (𝓝 (Split.outside p i a v x *
       (lineFn p j q a x - defect p (mag j) q a b * rightMode p a (mag j) x))) := by
  apply ((line_at hp hj q a hx hb).const_mul (Split.outside p i a v x)).congr'
  filter_upwards [eventually_lt_atBot (0:ℝ)] with T hT
  simp only [piece,Tilt.sampled,hT,hb,and_self,dite_eq_left]

lemma surface_eq (hp : Physical p P) (hj : 0<mag j) (i : Vec) (q a : Bool) (v e : ℝ)
    (hx : x≤b) (hb : b<0) :
    live p i j q a v e b x =
    innerDone p i j q a v e x - defect p (mag j) q a b * kernel p i j a v e x := by
  rw [live,now,(early hp hj i q a v hx hb).limUnder_eq,
    inner_agrees hj q a v hp i e (hx.trans_lt hb),mixedFn,kernel]
  ring

private lemma clockRegular (a : Bool) (v : ℝ) :
    Regular a (Bulk.power (Δ v)) := by
  refine ⟨⟨0,BDOrderBC.clock _ _⟩,1,fun x hx => ?_⟩
  rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr hx.2)]
  apply Real.rpow_le_one (neg_nonneg.mpr hx.2.le) (by linarith [hx.1])
  norm_num [Δ,ix]

lemma kernel_int (p : Model) (hi : 0<mag i) (hj : 0<mag j) (a : Bool) (v : ℝ)
    (he : 0<e) : IntegrableOn (kernel p i j a v e) (Iio 0) := by
  let x := mag i
  let N := I * MWZ.sign a * Bulk.cubic (Attach.d p) p.l * (-(x:ℂ)^2 * extNorm x) / p.Λ
  have d := (((regular_leg a hi).scale N).mul (clockRegular a v)).good he
  apply (d.contour p a hj).congr
  filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
  rw [kernel,Split.outside,Attach.current_weight p _ rfl hi a ht]
  have k := ofReal_ne_zero.mpr (mem_Iio.mp ht).ne
  simp only [CommonBC.outer,Attach.current,vel,Dyson.leg,Bulk.external,light,plane,
    N,x,ExchangeCarrier.speed]
  field_simp

lemma stable (hp : Physical p P) (hi : 0<mag i) (hj : 0<mag j)
    (l : integrals p i j q a v) (he : 0<e) :
    Stable (live p i j q a v e) (innerDone p i j q a v e) := by
  have t := Stable.cut (l.2 e he)
  have d := Stable.cut (kernel_int p hi hj a v he)
  apply (t.drop_sub (defect_zero p hj q a) d).congr _ (fun _ _ => rfl)
  exact fun b hb _ hx => (surface_eq hp hj i q a v e hx hb).symm

theorem change (hp : Physical p P) (hi : 0<mag i) (hj : 0<mag j)
    (l : integrals p i j q a v) :
    Change (Orders.A.mixed p i j q a v) (CommonOuter.cut (live p i j q a v)) 0 :=
  CommonOuter.change_stable (fun _ he => stable hp hi hj l he)
end MWZ.CommonA
