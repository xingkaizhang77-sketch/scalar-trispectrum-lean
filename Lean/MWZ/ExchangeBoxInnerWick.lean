module
public import MWZ.ExchangeBoxInner
/-! Apply the hard shift to the Wick sums at the actual momenta,
including both ways of attaching the two-mixing graph. No limiting
hard triangle is substituted in any of the three denominators. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeBox
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Attach
open MWZ.Boxes (cPath eTerm second)
variable {p : Model} {P : Bool → Wave} {K : Mom} {g : Action.Grad} {pot f u : Wave}
  {q x y : ℝ}

def pairBase (p : Model) (K : Mom) (s a : Bool) (x : ℝ) :=
  2 * ins p (.neutral s (K 0) (K 1)) a x *
    Window.external (K 0) (!s) a x * Window.external (K 1) (!s) a x

def bridge (p : Model) (K : Mom) (a b : Bool) (x y : ℝ) (i : Vec) :=
  ins p .current a x * ins p .current b y *
    Window.external (K 0) true a x * Window.external (K 2) true b y *
    link p i a b x y

def InnerAt (p : Model) (B : ℂ) (K : Mom) (q : ℝ) : Prop :=
  (∀ s a : Bool, ∀ x : ℝ, x<0 →
    HardRead p (K 2) a x (fun d b y => eTerm p B K s d ![a,b] ![x,y] q)
      (pairBase p K s a x * centered p a x q)) ∧
  ∀ a b : Bool, ∀ x y : ℝ, x<0 → y<0 →
    HardRead p (K 1) a x (fun d c z => cPath p B K d ![a,b,c] ![x,y,z] q)
      (bridge p K a b x y (K 0 + K 1) * centered p b y q) ∧
    HardRead p (K 1) b y (fun d c z => second p B K d ![a,b,c] ![x,y,z] q)
      (bridge p K a b x y (K 0 + ray q) * centered p a x q)

set_option maxHeartbeats 800000 in
theorem innerAt (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0)
    (hq : 0<q) (h₀ : 0<mag (K 0+K 1)) (h₁ : 0<mag (K 1)) (h₂ : 0<mag (K 2))
    (hm : 0<mag (K 0+ray q)) : InnerAt p (f 0) K q := by
  have hpr : pref p ≠ 0 :=
    div_ne_zero (ofReal_ne_zero.mpr ha) (ofReal_ne_zero.mpr p.scale_pos.ne')
  constructor
  · intro s a x hx
    apply hard_read hp ha h₂ hx
    intro d b y hy
    have eq : eTerm p (f 0) K s d ![a,b] ![x,y] q =
        HE p K true s d ![a,b] ![x,y] * centered p a x q := by
      apply peel_eq hp hx hq a (HE p K true s d ![a,b] ![x,y])
      exact reduceE h (k:=Attach.route K q)
        (by change 0<mag (ray q);rwa [radial hq]) true h₂ s d ![a,b] ![x,y]
    rw [eq]
    simp only [HE,pairBase,weight,link,Matrix.cons_val_zero,Matrix.cons_val_one]
    field_simp
  intro a b x y hx hy
  have good {z : ℝ} (hz : z<0) : Tilt.neg ![x,y,z] := by
    intro i
    fin_cases i <;> simp [hx,hy,hz]
  constructor
  · apply hard_read hp ha h₁ hx
    intro d c z hz
    rw [left_at h hp h₀ h₁ d _ _ (good hz) hq]
    have m : prop p (K 1) ![a,b,c] ![x,y,z] 0 2 = link p (K 1) a c x z := rfl
    have n : prop p (K 0 + K 1) ![a,b,c] ![x,y,z] 0 1 = link p (K 0 + K 1) a b x y := rfl
    simp [leftC,HC,m,n,bridge,weight]
    field_simp
  · apply hard_read hp ha h₁ hy
    intro d c z hz
    rw [right_at h hp h₀ h₁ d _ _ (good hz) hq hm]
    have m : prop p (Attach.route K q 1) ![a,b,c] ![x,y,z] 1 2 = link p (K 1) b c y z := rfl
    have n : prop p (Attach.route K q 0 + Attach.route K q 3) ![a,b,c] ![x,y,z] 0 1 =
        link p (K 0 + ray q) a b x y := rfl
    rw [rightC,m,n]
    simp [HC,Attach.route,bridge,weight]
    field_simp

def InnerPaths (D : Central.Data) (p : Model) : Prop :=
  ∀ K, Central.route D K → ∀ X, PhysicalPath X K → ∀ᶠ q in pos0,
    InnerAt p p.BG (X q) q ∧ InnerAt p p.BG (cycle (X q)) q ∧
      InnerAt p p.BG (cycle (cycle (X q))) q

theorem innerPaths (D : Central.Data) (h : EOM p g pot f u) (hp : Physical p P)
    (ha : p.α ≠ 0) (hb : f 0 = p.BG) : InnerPaths D p := by
  have t {K X} {i j k : ℝ} (a : Shape K i j k) (w : PhysicalPath X K) :
      ∀ᶠ q in pos0, InnerAt p p.BG (X q) q := by
    obtain ⟨_,_,m⟩ := controls a w.1
    filter_upwards [m,self_mem_nhdsWithin] with q v hq
    rw [← hb]
    exact innerAt h hp ha hq v.link (v.lo.trans_le v.y.1) (v.lo.trans_le v.z.1) v.moved
  intro K a X w
  exact (t a.1.R w).and ((t a.1.T w.rotate).and (t a.1.U w.rotate.rotate))

end MWZ.ExchangeBox
