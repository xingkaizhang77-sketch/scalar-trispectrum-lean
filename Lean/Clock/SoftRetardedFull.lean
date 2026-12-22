module
public import Clock.SoftRetardedBD
/-! Soft derivative mixing on both branches. The charged and derivative
sources act on the same external leg. Their combined clock coefficient
is c times the charged coefficient, including at c = 0. -/
open Complex Filter Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SoftRetarded
open InIn

variable {k m s : ℝ} (L : Kernel k (Δ m)) (l : ℝ) (c : ℂ)

def total (k l m : ℝ) (c s : ℂ) (hs : s^2 = 1) :=
  source (-l) I (-2*(1-c)*l*χ 1 l m) (external k s hs)

lemma coeff_id : χ 1 l m * (3-Δ m-ix (-l)) * (Δ m-ix (-l)) = 1 := by
  have e : (3-Δ m-ix (-l))*(Δ m-ix (-l)) = (m:ℂ)^2+9/4-l^2+3*ix l := by
    unfold Δ ix
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [mul_assoc,e,χ,div_mul_cancel₀ _ (bg_ne l m),ofReal_one]

private lemma charge_eq (b : Cutoffs) (s : ℂ) (hs : s^2=1) :
    charge (b.window (-l) m) (external k s hs) = -bareSource l k s hs := by
  ext t : 1
  simp [charge,Cutoffs.window,bareSource,source]
  ring

private lemma full_eq (b : Cutoffs) (s : ℂ) (hs : s^2=1) :
    full (b.window (-l) m) (external k s hs) (1-c) (-↑l) (χ 1 l m) = -total k l m c s hs := by
  ext t : 1
  simp [full,neutral,charge,Cutoffs.window,total,source]
  ring

private lemma negBoth (a b : ℝ) (F G : Wave) (x : ℝ) :
    plus L a b (-F) (-G) x = -plus L a b F G x := by
  have h (u J : Wave) : density u (-J) = fun t => -density u J t := by
    ext t : 1; simp [density,neg_div]
  simp only [plus,h,intervalIntegral.integral_neg]
  ring

private def dual := backward ((Cutoffs.mk (-1) (-1) (by norm_num) (by norm_num)).window 0 m) L 0

private lemma rotate (a b : ℝ) (F G : Wave) (x : ℝ) :
    plus (dual L) a b G F x = minus L a b F G x := by
  have h (J : Wave) : density (fun t => -L.v t) J = fun t => -density L.v J t := by
    ext t : 1; simp [density,neg_div]
  simp only [plus,dual,backward,minus,h,intervalIntegral.integral_neg]
  ring

private lemma negData {u v : Wave} (h : BDData k s u v) :
    BDData k s (fun t => -u t) (fun t => -v t) := by
  obtain ⟨A,b,d⟩ := h
  refine ⟨-A,?_,?_⟩
  · simpa [neg_div] using b.neg
  · simpa [neg_div] using d.neg

variable {ι : Type} {f : Filter ι} (C : ι → Cutoffs)
  (ha : Tendsto (fun i => (C i).a) f atBot)
  (hb : Tendsto (fun i => (C i).b) f future)

include ha hb in
private theorem shift (hm : m ≠ 0) (hs : (s:ℂ)^2=1)
    (hu : BDData k (-s) L.u L.du) (hv : BDData k s L.v L.dv) (x : ℝ) (hx : x < 0) :
    let ht : (-↑s:ℂ)^2=1 := by simpa using hs
    Tendsto (fun i =>
      plus L (C i).a (C i).b (total k l m c s hs) (total k l m c (-↑s) ht) x -
      (c*plus L (C i).a (C i).b (bareSource l k s hs) (bareSource l k (-↑s) ht) x +
        I*(1-c)*χ 1 l m*(power (ix (-l)) x*(external k s hs).f x))) f (𝓝 0) := by
  let ht : (-↑s:ℂ)^2=1 := by simpa using hs
  have e := shiftError_zero (-l) s hs (extNorm k) (1-c) (χ 1 l m) L hm hu hv (coeff_id l) x hx C ha hb
  rw [← neg_zero (G := ℂ)]
  apply e.neg.congr'
  refine .of_forall fun i => ?_
  let w := (C i).window (-l) m
  let U := external k s hs
  let V := external k (-↑s) ht
  have a := (from_ordered L w (ccharge w U) (ccharge w V)).1
  have b := (from_ordered L w (cfull w U (1-c) (↑(-l)) (χ 1 l m))
    (cfull w V (1-c) (↑(-l)) (χ 1 l m))).1
  simp only [shiftError]
  erw [a,b]
  simp only [w,U,V,ofReal_neg,charge_eq,full_eq,negBoth]
  simp only [Cutoffs.window,external]
  ring

def remnant (k l m : ℝ) (c s : ℂ) (hs : s^2=1) (R : Wave) : Wave := fun x =>
  c*R x + I*(1-c)*χ 1 l m*(power (ix (-l)) x*((external k s hs).f x-extNorm k))

private lemma small {R : Wave} (h : quad R) (s : ℂ) (hs : s^2 = 1) :
    quad (remnant k l m c s hs R) :=
  (h.const_mul_left c).add (((phase_bounded (-l)).times
    (light_jet k s (extNorm k) hs).value).const_mul_left (I*(1-c)*χ 1 l m))

private lemma combine_limits {A B : ι → ℂ} {x : ℝ} {Z : ℂ} {R : Wave} (s : ℂ) (hs : s^2=1)
    (a : Tendsto (fun i => A i - (c*B i + I*(1-c)*χ 1 l m*
      (power (ix (-l)) x*(external k s hs).f x))) f (𝓝 0))
    (b : Tendsto B f (𝓝 (Z + (localTerm (-l) m I (extNorm k) x + R x)))) :
    Tendsto A f (𝓝 (c*Z + (localTerm (-l) m I (extNorm k) x + remnant k l m c s hs R x))) := by
  have h := a.add ((b.const_mul c).add_const
    (I*(1-c)*χ 1 l m*(power (ix (-l)) x*(external k s hs).f x)))
  simp only [sub_add_cancel,zero_add] at h
  convert h using 2
  simp only [localTerm,remnant,weight,χ,ofReal_one,ofReal_neg,neg_neg,neg_sq]
  ring

variable (H : Vacuum k m)

include ha hb in
/-- With both mixings present, the common clock term is exactly c
times the finite part of (B.1). The leading contact term is independent
of c. No division by c is involved. -/
theorem full_mixing (hm : m ≠ 0) :
    let F := total k l m c (-1) (by norm_num)
    let G := total k l m c 1 (by norm_num)
    ∃ R S : Wave, quad R ∧ quad S ∧
      R = remnant k l m c (-1) (by norm_num) (pastTail k l m H (-1) (by norm_num)) ∧
      S = remnant k l m c 1 (by norm_num) (pastTail k l m H 1 (by norm_num)) ∧
      ∀ x : ℝ, x < 0 →
        Tendsto (fun i => plus H.kernel (C i).a (C i).b F G x) f
          (𝓝 (c*W H l x + (localTerm (-l) m I (extNorm k) x + R x))) ∧
        Tendsto (fun i => minus H.kernel (C i).a (C i).b F G x) f
          (𝓝 (c*W H l x + (localTerm (-l) m I (extNorm k) x + S x))) := by
  obtain ⟨R,S,r,s,rfl,rfl,v⟩ := vacuum_mixing C ha hb H l hm
  refine ⟨_,_,small (k := k) (m := m) l c r (-1) (by norm_num),
    small (k := k) (m := m) l c s 1 (by norm_num),rfl,rfl,?_⟩
  intro x hx
  have p := shift H.kernel l c C ha hb hm (s := -1) (by norm_num)
    (by rw [neg_neg]; exact H.posData) H.negData x hx
  have q := shift (dual H.kernel) l c C ha hb hm (s := 1) (by norm_num)
    (negData H.negData) H.posData x hx
  simp only [total,bareSource,ofReal_neg,ofReal_one,neg_neg] at p
  simp only [total,bareSource,ofReal_one,rotate] at q
  obtain ⟨a,b⟩ := v x hx
  have e (i : ι) := from_ordered H.kernel ((C i).window (-l) m) (rgP (k := k) l) (rgM (k := k) l)
  simp only [plusLine,(e _).1] at a
  simp only [minusLine,(e _).2] at b
  exact ⟨combine_limits l c (-1) (by norm_num) p a,combine_limits l c 1 (by norm_num) q b⟩

end Clock.Bulk.SoftRetarded
