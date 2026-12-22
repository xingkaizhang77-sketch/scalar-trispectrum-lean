module
public import MWZ.ExchangePinchSource
/-! The exact physical charged response, including its undetermined
homogeneous part, satisfies the equation with the original source. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangePinch
open MWZ.Window MWZ.External MWZ.ExchangeCharged MWZ.ExchangeCarrier
open MWZ.ExchangeAbel (Equation)

structure Setup (p : Model) (P : Bool → Wave) (r : ℝ) (F : Bool → Wave) : Prop where
  pos : 0<r
  loc : ∀ a, Local p a (fun _ => r) (fun b _ => F b)
  route : ∀ a, Routed p P a (fun _ => r) (fun _ => r) (fun b _ => F b)
  test : ∀ a, Guard (fun x => exp (speed a*r*x)*hard p r a F x)

variable {p : Model} {P F : Bool → Wave} {r t v : ℝ} {i : Vec}

theorem setup (hp : Physical p P) (ha : p.α≠0) (c : Bool)
    (hr : 0<r) (ht : 0<t) (hi : 0<mag i) (hs : r<t+mag i) :
    Setup p P r (source p c r t i) := by
  obtain ⟨a,b⟩ := stationary hp ha c hr ht hi hs
  exact ⟨hr,a,b,fun u => hard_guard hp ha hr ht hi hs u c⟩

variable (d : Setup p P r F)
include d

lemma Setup.reg (a : Bool) : Reg (hard p r a F) := by
  have e := field_reg p a d.pos
  apply ((((d.loc a).loc 0).add (e.1.mul continuousOn_const)).sub (e.2.mul continuousOn_const)).congr
  exact fun x hx => ((glue (fun _ => d.pos) (d.loc a) (d.route a) 0).2 x hx).1

lemma Setup.bound (a : Bool) :
    ∃ B : ℝ, 0≤B ∧ ∀ x ∈ ExchangeLate.late, ‖hard p r a F x‖ ≤ B := by
  obtain ⟨B,b⟩ := (d.loc a).bound
  obtain ⟨M,n,w⟩ := field_bound p
  let f := fun b (_ : ℝ) => F b
  refine ⟨max B 0 + M * ‖leftConst p a (fun _ => r) f 0‖ +
    M * ‖rightConst p a (fun _ => r) f 0‖,by positivity,?_⟩
  intro x hx
  have lip := w a _ d.pos _ hx.2
  have y := mul_le_of_le_one_right n (Real.rpow_le_one
    (neg_pos.mpr hx.2).le (show -x≤1 by linarith [hx.1]) (by norm_num : (0:ℝ)≤3/2))
  change ‖phys p a (fun _ => r) f 0 x‖ ≤ _
  rw [((glue (fun _ => d.pos) (d.loc a) (d.route a) 0).2 x hx.2).1]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_right (lip.2.trans y) (norm_nonneg _))
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add ((b 0 x hx).trans (le_max_left _ _))
    (mul_le_mul_of_nonneg_right (lip.1.trans y) (norm_nonneg _))

lemma Setup.eqn (a : Bool) (hv : v^2=p.m^2) :
    ∃ V, Equation r (Δ v) (hard p r a F) V (F a) := by
  let U := leftMode p a r
  let V := rightMode p a r
  let f := fun b (_ : ℝ) => F b
  let A := primi V (F a) (-1)
  let B := freeConst p a (fun _ => r) f 0 - primi U (F a) (-1)
  let M := left (-1) A V (F a)
  let N := right (-1) B U (F a)
  obtain ⟨u,b,k⟩ := free_pair p a d.pos
  have g : Reg (F a) := (d.loc a).regular a 0
  have same (x : ℝ) (hx : x<0) : hard p r a F x = combine U V M N x := by
    have z := ((glue (fun _ => d.pos) (d.loc a) (d.route a) 0).2 x hx).2
    have h := (carry ((d.route a a).left) (q:=0) (density_cont u g) hx).2.2
    have j := (carry ((d.route a a).right) (q:=0) (density_cont b g) hx).2.2
    change phys p a (fun _ => r) f 0 x = _
    rw [z,h,j]
    simp only [combine,U,V,M,N,left,right,A,B,f,L,R]
    simp only [intervalIntegral.integral_symm (a:=x) (b:=(-1:ℝ))]
    ring
  have j := convolution neg_one_lt_zero neg_one_lt_zero u b k g A B
  refine ⟨combine (dleft p a r) (dright p a r) M N,?_,?_⟩
  · intro x hx
    exact (j x hx).1.congr_of_eventuallyEq ((eventually_lt_nhds hx).mono fun y hy => same y hy)
  intro x hx
  have b : Δ p.m*(3-Δ p.m) = Δ v*(3-Δ v) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with rfl|rfl
    · rfl
    simp only [Δ,ix,ofReal_neg]
    ring
  rw [same x hx,potential,← b]
  exact (j x hx).2

lemma Setup.endformula (a : Bool) (x : ℝ) (hx : x<0) :
    hard p r a F x =
      leftMode p a r x * primi (rightMode p a r) (F a) x +
      rightMode p a r x * (span (leftMode p a r) (F a) (F (!a)) x -
        primi (leftMode p a r) (F (!a)) x) := by
  obtain ⟨u,b,_⟩ := free_pair p a d.pos
  have j := (carry (d.route a a).right (q:=0) (density_cont b ((d.loc a).regular a 0)) hx)
  have h := (carry (d.route a (!a)).left (q:=0) (density_cont u ((d.loc a).regular (!a) 0)) hx)
  exact (release hx ((d.loc a).gapInt 0 x hx) j.1 h.1 j.2.1 h.2.1).2.2

end MWZ.ExchangePinch
