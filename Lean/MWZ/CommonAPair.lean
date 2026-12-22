module
public import MWZ.CommonA
/-! Preserve the fixed-switch values, not only the final Abel limits,
through the two tensor contractions and the original tree sum. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonA
open MWZ.Window MWZ.Spectrum MWZ.External MWZ.FiniteCollapsed MWZ.General
open MWZ.Orders (Twice Three Proven)
open MWZ.CommonOuter (Change)
set_option maxHeartbeats 900000
variable {p : Model} {P : Bool → Wave} {i j : Vec} {K : Mom} {s : ℝ}
  {F G H J : Orders.Field} {x y : ℂ}

/-- All entries other than the nested hard term are unchanged. -/
def shared (e : ℝ) (w : ℝ × ℝ) : Protocol.Term → ℂ
  | .inr (.inr fn) => ∫ t in w.1..w.2, damping e (-t) * (-1/(t:ℂ))^4 * now fn w.2 t
  | z => Orders.A.independent e w z

private lemma zero (F : Orders.Field) : Change F F 0 := by
  intro e _
  exact ⟨fun _ => 0,tendsto_const_nhds, .of_forall fun _ => by simp⟩

private lemma plus (h : Change F G 0) (g : Change H J 0) :
    Change (fun e w => F e w + H e w) (fun e w => G e w + J e w) 0 := by
  simpa only [add_zero] using h.add g

private lemma minus (h : Change F G 0) (g : Change H J 0) :
    Change (fun e w => F e w - H e w) (fun e w => G e w - J e w) 0 := by
  have m := h.add (g.scale (-1))
  simp only [mul_zero,add_zero,neg_one_mul,←sub_eq_add_neg] at m
  exact m

private lemma patch (L : Orders.Field)
    {V W X Y : Orders.Field}
    (f : Change F G 0) (g : Change H J 0) (j : Change V W 0) (m : Change X Y 0) :
    Change (fun e w => L e w + (F e w-H e w) + (V e w-X e w))
      (fun e w => L e w + (G e w-J e w) + (W e w-Y e w)) 0 :=
  plus (plus (zero L) (minus f g)) (minus j m)

theorem arm_change (hp : Physical p P) (hi : 0<mag i) (hj : 0<mag j)
    (l : armOK p i j) (q a u : Bool) :
    Change (fun e w => Protocol.hard (Orders.A.independent e w) p i j q a (index p.m u))
      (fun e w => Protocol.hard (shared e w) p i j q a (index p.m u)) 0 := by
  obtain ⟨_,h,t,r,s⟩ := l q a u
  let v := index p.m u
  let D := fun e w x y => Orders.A.independent e w (.inr (.inl (directFn p x y q a v, counter p x y q a v)))
  let B := fun e w x => Orders.A.independent e w (.inl (fun z => MWZ.Local.fp p (-x) x q z a v))
  let L := fun e w => average2 (B e w j) (B e w i) +
    (D e w i j - average2 (D e w (-j) j) (D e w (-i) i))
  exact patch L (change hp hi hj h) (change hp (by rwa [mag_flip] : 0<mag (-j)) hj t)
    (change hp hj hi r) (change hp (by rwa [mag_flip] : 0<mag (-i)) hi s)

/-- A common value already after both time endpoints, at each sufficiently
small positive switch, and the limit of these common values. -/
def Pair (F G : Orders.Field) (x : ℂ) : Prop :=
  ∃ f : Wave, Tendsto f pos0 (𝓝 x) ∧ ∀ᶠ e in pos0,
    Twice future atBot (fun b T => F e (T,b)) (f e) ∧
    Twice future atBot (fun b T => G e (T,b)) (f e)

lemma Pair.read (h : Pair F G x) : Three pos0 future atBot (fun e b T => G e (T,b)) x := by
  obtain ⟨f,d,t⟩ := h
  exact ⟨f,d,t.mono fun _ z => z.2⟩

lemma Pair.change (h : Proven F x) (d : Change F G 0) : Pair F G x := by
  obtain ⟨f,t,r⟩ := h.pastFirst
  refine ⟨f,t,?_⟩
  filter_upwards [r,self_mem_nhdsWithin] with e y he
  refine ⟨y,?_⟩
  obtain ⟨M,u,v⟩ := y
  obtain ⟨N,a,b⟩ := d e he
  have g := u.sub a
  rw [sub_zero] at g
  refine ⟨_,g,?_⟩
  filter_upwards [v,b] with s w k
  exact (w.sub k).congr fun _ => by ring

lemma Pair.same (h : Proven F x) : Pair F F x := Pair.change h (zero _)

private lemma twice_bin {f g : ℝ → ℝ → ℂ}
    (i : Twice future atBot f x) (j : Twice future atBot g y)
    {op : ℂ → ℂ → ℂ} (c : Continuous (fun v : ℂ × ℂ => op v.1 v.2)) :
    Twice future atBot (fun b T => op (f b T) (g b T)) (op x y) := by
  obtain ⟨_,u,v⟩ := i
  obtain ⟨_,l,r⟩ := j
  refine ⟨_,c.continuousAt.tendsto.comp (u.prodMk_nhds l),?_⟩
  filter_upwards [v,r] with b m n using c.continuousAt.tendsto.comp (m.prodMk_nhds n)

lemma Pair.bin (h : Pair F G x) (d : Pair H J y)
    {op : ℂ → ℂ → ℂ} (c : Continuous (fun v : ℂ × ℂ => op v.1 v.2)) :
    Pair (fun e w => op (F e w) (H e w)) (fun e w => op (G e w) (J e w)) (op x y) := by
  obtain ⟨_,u,v⟩ := h
  obtain ⟨_,l,r⟩ := d
  refine ⟨_,c.continuousAt.tendsto.comp (u.prodMk_nhds l),?_⟩
  filter_upwards [v,r] with e m n using ⟨twice_bin m.1 n.1 c,twice_bin m.2 n.2 c⟩

lemma Pair.add (h : Pair F G x) (d : Pair H J y) :
    Pair (fun e w => F e w+H e w) (fun e w => G e w+J e w) (x+y) :=
  h.bin d (op:=(·+·)) (by fun_prop)

lemma Pair.mul (h : Pair F G x) (d : Pair H J y) :
    Pair (fun e w => F e w*H e w) (fun e w => G e w*J e w) (x*y) :=
  h.bin d (op:=(·*·)) (by fun_prop)

lemma Pair.scale (h : Pair F G x) (c : ℂ) :
    Pair (fun e w => c*F e w) (fun e w => c*G e w) (c*x) :=
  (Pair.same (Orders.fixed _)).mul h

lemma Pair.congr (h : Pair F G x) (f : ∀ e T b, T<0 → b<0 → F e (T,b)=H e (T,b))
    (g : ∀ e T b, T<0 → b<0 → G e (T,b)=J e (T,b)) : Pair H J x := by
  obtain ⟨u,v,w⟩ := h
  refine ⟨u,v,?_⟩
  filter_upwards [w] with e t
  have r {F G : Orders.Field} (d : Twice future atBot (fun b T => F e (T,b)) (u e))
      (a : ∀ T b, T<0 → b<0 → F e (T,b)=G e (T,b)) :
      Twice future atBot (fun b T => G e (T,b)) (u e) := by
    obtain ⟨_,l,m⟩ := d
    refine ⟨_,l,?_⟩
    filter_upwards [m,Orders.negTop] with b j k
    exact j.congr' ((eventually_lt_atBot 0).mono fun T hT => a T b hT k)
  exact ⟨r t.1 (f e),r t.2 (g e)⟩
end MWZ.CommonA
