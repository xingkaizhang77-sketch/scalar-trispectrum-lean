module
public import MWZ.BDOrderBCBridge
public import MWZ.OrdersB
public import MWZ.OrdersC
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.ExchangeCharged
variable {W Y : Wave} {k t : ℝ} {p : Model}

lemma Lift.mul (f : Lift a r W F) (g : Lift a s Y G) :
    Lift a (r+s) (fun x => W x * Y x) (fun z => F z*G z) :=
  ⟨f.grade.mul g.grade,fun t ht => by rw [f.real _ ht,g.real _ ht]⟩
lemma Lift.div_time (f : Lift a r W F) (n : ℕ) :
    Lift a r (fun x => W x/(x:ℂ)^n) (fun z => F z/(eta z)^n) :=
  ⟨f.grade.div_time n,fun t ht => by rw [f.real _ ht,edge_eta ht]⟩
lemma Lift.scale (f : Lift a r W F) (c : ℂ) :
    Lift a r (fun x => c*W x) (fun z => c*F z) :=
  ⟨f.grade.scale c,fun t ht => by rw [f.real _ ht]⟩
lemma Admits.mono (f : Admits a r W) (j : r≤s) : Admits a s W := by
  obtain ⟨F,d,e⟩ := f
  exact ⟨F,d.mono j,e⟩
lemma Admits.congr (f : Admits a r W) (h : ∀ t<0, W t=Y t) : Admits a r Y := by
  obtain ⟨F,d,e⟩ := f
  exact ⟨F,d,fun t ht => (e t ht).trans (h t ht)⟩
lemma Admits.mul (f : Admits a r W) (g : Admits a s Y) :
    Admits a (r+s) (fun t => W t * Y t) := by
  obtain ⟨_,f⟩ := f
  obtain ⟨_,g⟩ := g
  exact ⟨_,f.mul g⟩
lemma Admits.div_time (f : Admits a r W) (n : ℕ) :
    Admits a r (fun t => W t/(t:ℂ)^n) := by
  obtain ⟨_,f⟩ := f
  exact ⟨_,f.div_time n⟩
lemma Admits.add (f : Admits a r W) (g : Admits a r Y) :
    Admits a r (fun t => W t + Y t) := by
  obtain ⟨_,d,e⟩ := f
  obtain ⟨_,m,l⟩ := g
  exact ⟨_,d.add m,fun t ht => by rw [e _ ht,l _ ht]⟩
lemma Admits.sub (f : Admits a r W) (g : Admits a r Y) :
    Admits a r (fun t => W t - Y t) := by
  obtain ⟨_,d,e⟩ := f
  obtain ⟨_,m,l⟩ := g
  exact ⟨_,d.sub m,fun t ht => by rw [e _ ht,l _ ht]⟩
lemma Admits.scale (f : Admits a r W) (c : ℂ) :
    Admits a r (fun t => c * W t) := by
  obtain ⟨_,f⟩ := f
  exact ⟨_,f.scale c⟩
lemma Admits.flip (f : Admits (!a) r W) : Admits a r (fun t => conj (W t)) := by
  obtain ⟨F,d,e⟩ := f
  refine ⟨conj ∘ F ∘ conj,⟨?_,?_⟩,?_⟩
  · intro z
    simpa using (d.diff (conj z)).conj_conj
  · intro δ hδ
    obtain ⟨θ,C,N,p,j,k,h⟩ := d.bound δ hδ
    refine ⟨θ,C,N,p,j,k,fun x hx y hy => ?_⟩
    have b : conj (pt a x y) = pt (!a) x y := by cases a <;> simp [coord,tangent]
    simpa [b] using h x hx y hy
  · intro t ht
    simp [show conj (LogPlane.edge t) = LogPlane.edge t by simp [LogPlane.edge],e _ ht]
lemma clock (a : Bool) (s : ℂ) : Admits a 0 (Bulk.power s) := by
  refine ⟨_,timePower a s,fun t ht => ?_⟩
  rw [Bulk.power,cpow_def_of_ne_zero (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'),LogPlane.edge,
    ← ofReal_log (neg_pos.mpr ht).le,mul_comm]
lemma time (a : Bool) : Admits a 0 (fun t => (t:ℂ)) :=
  ⟨_,etaBound a,fun _ => edge_eta⟩
lemma number (a : Bool) (c : ℂ) : Admits a 0 (fun _ => c) :=
  ⟨_,fixed a c,fun _ _ => rfl⟩
lemma Admits.tmul (f : Admits a r W) : Admits a r (fun t => (t:ℂ)*W t) := by
  simpa using (time a).mul f
lemma Admits.tneg (f : Admits a r W) : Admits a r (vel W) := by
  apply (f.tmul.scale (-1)).congr
  intro t _
  simp [vel]
lemma Admits.lmul (f : Admits a 0 W) (g : Admits a s Y) : Admits a s (fun t => W t * Y t) := by
  simpa using f.mul g
lemma Admits.rmul (f : Admits a r W) (g : Admits a 0 Y) : Admits a r (fun t => W t * Y t) := by
  simpa using f.mul g
lemma exponential (a : Bool) (hk : 0<k) :
    Admits a (-k) (fun t => exp (ExchangeCarrier.speed a*k*t)) := by
  refine ⟨_,plane_bound hk a,fun t ht => ?_⟩
  rw [planeWave,edge_eta ht,ExchangeCarrier.speed]
  congr 1
  ring
lemma light_f (a : Bool) (hk : 0<k) : Admits a (-k) (Dyson.leg k a).f := by
  apply (((number a 1).add ((time a).scale (I*k*Dyson.branchSign a))).lmul
    ((exponential a hk).scale (extNorm k))).congr
  intro t _
  simp only [Dyson.leg,Bulk.external,light,plane,ExchangeCarrier.speed]
  rw [show -I * Dyson.branchSign a * k = -I*k*Dyson.branchSign a by ring]
  simp only [mul_assoc]
lemma light_v (a : Bool) (hk : 0<k) : Admits a (-k) (Dyson.leg k a).v := by
  apply (((time a).scale ((k:ℂ)^2)).lmul
    ((exponential a hk).scale (extNorm k))).congr
  intro t _
  simp only [Dyson.leg,Bulk.external,light,plane,ExchangeCarrier.speed]
  rw [show -I * Dyson.branchSign a * k = -I*k*Dyson.branchSign a by ring]

def large (p : Model) (a : Bool) (k : ℝ) (z : ℂ) :=
  if a then LogPlane.pos k p.m z else -(I*LogPlane.neg k p.m z)
def small (p : Model) (a : Bool) (k : ℝ) (z : ℂ) :=
  if a then I*LogPlane.neg k p.m z else LogPlane.pos k p.m z

lemma large_real (p : Model) (a : Bool) (hk : 0<k) (ht : t<0) :
    large p a k (LogPlane.edge t) = leftMode p a k t := by
  have hm : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  rw [large,LogPlane.edge,pos_real hk hm,neg_real hk hm,edge_time ht,leftMode]
lemma small_mode (p : Model) (a : Bool) (hk : 0<k) :
    Lift a 0 (rightMode p a k) (small p a k) := by
  have hm : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  constructor
  · cases a
    · exact (modes hk hm false).1
    · exact (modes hk hm true).1.scale I
  · intro t ht
    rw [small,LogPlane.edge,pos_real hk hm,neg_real hk hm,edge_time ht,rightMode]
lemma large_mode (p : Model) (a : Bool) (hk : 0<k) :
    Lift a k (leftMode p a k) (large p a k) := by
  have hm : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  refine ⟨?_,fun _ => large_real p a hk⟩
  cases a
  · exact ((modes hk hm false).2.scale I).neg
  · exact (modes hk hm true).2
lemma other_mode (p : Model) (a : Bool) (hk : 0<k) :
    Lift (!a) 0 (leftMode p a k) (large p a k) := by
  have hm : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  refine ⟨?_,fun _ => large_real p a hk⟩
  cases a
  · exact ((modes hk hm true).1.scale I).neg
  · exact (modes hk hm false).1
end MWZ.BDOrderBC
