module
public import MWZ.OrdersFlat
public import MWZ.OrdersInner
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders.A
open MWZ.Spectrum (pos0)
open MWZ.General MWZ.Window MWZ.External MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded (endFilter)

def independent (e : ℝ) (w : ℝ × ℝ) : Protocol.Term → ℂ
  | .inl F => mean F e w
  | .inr (.inl (F,ct)) => quantity (fun x => (-1/(↑(-x):ℂ))^4 * F (-x)) ct e w
  | .inr (.inr K) => ∫ t in w.1..w.2, damping e (-t) * (-1/(t:ℂ))^4 *
        limUnder endFilter (fun c => K c t)

def mixed (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : Field :=
  fun e w => independent e w (.inr (.inr (piece p i j q a v)))

def moved (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : Field :=
  fun e w => mixed p i j q a v e w - mixed p (-j) j q a v e w

def leaf (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) :=
  ∀ t, t<0 → Ribbon (fun w => piece p i j q a v w t)
    (limUnder endFilter (fun w => piece p i j q a v w t))

def Arm (p : Model) (i j : Vec) :=
  ∀ q a u : Bool, let v := index p.m u
    leaf p i j q a v ∧ leaf p (-j) j q a v ∧
    ∃ Z, Proven (moved p i j q a v) Z ∧ Tendsto (mixDifference p i j q a v) pos0 (𝓝 Z)

variable {p : Model} {P : Bool → Wave} {i j : Vec} {q a : Bool} {v : ℝ}

lemma ribbon (hj : 0<mag j) (h : integrals p i j q a v) : leaf p i j q a v := by
  intro t ht
  exact ((separate_all hj p q a).scale _).complete ht (h.1 t ht)

lemma path_arm {R : ℝ} (hp : Physical p P) (ha : p.α≠0)
    (hr : 0<R) {i j : ℝ → Vec}
    (hi : Tendsto (fun x => mag (i x)) pos0 (𝓝 R))
    (hj : Tendsto (fun x => mag (j x)) pos0 (𝓝 R)) :
    ∀ᶠ s in pos0, Arm p (i s) (j s) := by
  simp only [Arm,eventually_all]
  intro q a b
  let v := index p.m b
  obtain ⟨g,L,d,_⟩ := compare_both hp ha hr hi hj q a v
  filter_upwards [g,d,hj.eventually (lt_mem_nhds hr)] with s h l t
  refine ⟨ribbon t h.1,ribbon t h.2,L s,?_,l⟩
  let W := fun e x => innerDone p (i s) (j s) q a v e x - innerDone p (-(j s)) (j s) q a v e x
  have y : Tendsto (fun e => ∫ x in Iio (0:ℝ), W e x) pos0 (𝓝 (L s)) := by
    apply l.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (integral_sub (h.1.2 _ he) (h.2.2 _ he)).symm
  have r : Proven (fun e w => ∫ t in w.1..w.2, W e t) (L s) := by
    refine ordinary ?_ (fun _ he => (h.1.2 _ he).sub (h.2.2 _ he)) y
    intro e t _
    simp [W,innerDone,damping,mul_sub,mul_assoc]
  apply r.congr
  intro e he T x ht _ hn
  exact intervalIntegral.integral_sub (local_of (h.1.2 _ he) _ _ (ht.trans neg_one_lt_zero) hn)
    (local_of (h.2.2 _ he) _ _ (ht.trans neg_one_lt_zero) hn)

def Hard (p : Model) (i j : Vec) :=
  ∀ q a u, Proven (fun e w => Protocol.hard (independent e w) p i j q a (index p.m u))
    (side p i j q a (index p.m u))

lemma hard (hi : 0<mag i) (hj : 0<mag j)
    (g : Arm p i j) (f : Arm p j i) : Hard p i j := by
  intro q a u
  let v := index p.m u
  obtain ⟨_,_,X,x,x'⟩ := g q a u
  obtain ⟨_,_,Y,y,y'⟩ := f q a u
  have h1 := (((equalArm p hj q a u).result.add (equalArm p hi q a u).result).scale (1/2))
  have h2 := (directA p hi hj q a v).sub
    (((directA p (by rwa [mag_flip] : 0<mag (-j)) hj q a v).add
      (directA p (by rwa [mag_flip] : 0<mag (-i)) hi q a v)).scale (1/2))
  have z {j : Vec} (b : 0<mag j) := (MWZ.Local.read_fp p (-j) j q b (mag_flip _) (neg_add_cancel _) a u).2
  have t1 := ((z hj).add (z hi)).scale (1/2)
  have t2 := (projected_direct p hi hj q a v).add ((((projected_direct p
    (by rwa [mag_flip] : 0<mag (-j)) hj q a v).add (projected_direct p
    (by rwa [mag_flip] : 0<mag (-i)) hi q a v)).scale (1/2)).scale (-1))
  simp only [neg_one_mul,←sub_eq_add_neg] at t2
  have t3 : Evaluates (fun e _ => mixDifference p i j q a v e) X :=
    ⟨_,fun _ _ => tendsto_const_nhds,x'⟩
  have t4 : Evaluates (fun e _ => mixDifference p j i q a v e) Y :=
    ⟨_,fun _ _ => tendsto_const_nhds,y'⟩
  change Proven _ (SK.abel (response p i j q a v))
  have eq := SK.abel_eq (((t1.add t2).add t3).add t4)
  rw [show SK.abel (response p i j q a v) = _ from eq]
  exact (((h1.add h2).add x).add y)

end MWZ.Orders.A
