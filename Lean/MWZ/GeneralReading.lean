module
public import MWZ.GeneralProjection
/-! A single reading of the selected Dyson terms, with a common soft
momentum and no phase sampling. The central cut is added back at the
actual hard energies. Both limiting operations at the common future
endpoint precede removal of the positive switch. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window MWZ.Window.Split MWZ.External MWZ.Spectrum MWZ.FiniteCollapsed
open MWZ.Moving (Block)

open MWZ.ExchangeDiff (surface)
open MWZ.Sector (clip)
set_option maxHeartbeats 1000000

def atEnds (p : Model) (K : Mom) (s e x : ℝ) :=
  combine p K s (fun q a v => response p (K 0) (K 1) q a v e x)
    (fun q a v => response p (K 2) (K 3) q a v e x)

def rect (p : Model) (K : Mom) (s : ℝ) :=
  combine p K s (side p (K 0) (K 1)) (side p (K 2) (K 3))

def armOK (p : Model) (i j : Vec) :=
  ∀ q a u : Bool, let v := index p.m u
    Evaluates (response p i j q a v) (side p i j q a v) ∧
    integrals p i j q a v ∧ integrals p (-j) j q a v ∧
    integrals p j i q a v ∧ integrals p (-i) i q a v

variable {p : Model} {K : Mom} {s : ℝ}

lemma tensor_eval (L R : ℝ → ℝ → Data) (l r : Data) (f : Bool)
    (h : ∀ b a, Evaluates (fun e x => L e x b a) (l b a))
    (g : ∀ b a, Evaluates (fun e x => R e x b a) (r b a)) :
    Evaluates (fun e x => tensor (L e x) (R e x) f) (tensor l r f) := by
  cases f <;> simp only [tensor,Bool.false_eq_true,ite_false,ite_true,Fintype.sum_bool]
  · exact ((h _ _).mul ((g _ _).add (g _ _))).add ((h _ _).mul ((g _ _).add (g _ _)))
  · exact (((h _ _).add (h _ _)).mul (g _ _)).add (((h _ _).add (h _ _)).mul (g _ _))

lemma atEnds_eval (s : ℝ) (h : armOK p (K 0) (K 1)) (g : armOK p (K 2) (K 3)) :
    Evaluates (atEnds p K s) (rect p K s) := by
  let F (i j : Vec) (q : Bool) (e x : ℝ) :=
    weighted s p.m (fun a v => response p i j q a v e x)
  have t {i j : Vec} (k : armOK p i j) (q b a : Bool) :
      Evaluates (fun e x => F i j q e x b a) (weighted s p.m (side p i j q) b a) := by
    simp only [F,Split.weighted,Fintype.sum_bool]
    exact (((k q a true).1).scale _).add (((k q a false).1).scale _)
  have y (q : Bool) := tensor_eval (F (K 0) (K 1) q) (F (K 2) (K 3) (!q)) _ _
    (flipAt K) (t h q) (t g (!q))
  unfold atEnds rect combine
  simp only [Fintype.sum_bool]
  exact (y true).add (y false)

def raw (p : Model) (K : Mom) (s e x y : ℝ) :=
  let w := clip (surface x) y
  GeneralDyson.switched (Selection.selected Selection.pair Link.ledger) w p p.BG K e -
    Sample.channel p K (BD.Schlafli.approxMode s p.m) e 0 collapsed w

def stage (p : Model) (K : Mom) (s e x : ℝ) :=
  GeneralDiff.remainder (surface x) p K s e + atEnds p K s e x

def read (p : Model) (K : Mom) (s : ℝ) :=
  GeneralDiff.value p K s + rect p K s

structure Fixed (p : Model) (K : Mom) (s : ℝ) : Prop where
  ledger : ∀ w, GeneralDyson.Readout w p p.BG K s
  identity : ∀ w, orders (Selection.selected Selection.pair Link.ledger) w p p.BG K =
    Sample.error p K s 0 0 w + cut w p K s + ordered w p K
  terms : ∀ w i j q a v,
    placed p i j q w a v = rawAt w p i j q a v + fix p i j q w a v ∧
    (0<mag j → mix w p i j q a v = ∫ t, piece p i j q a v w t ∂window w) ∧
    triplet w p i j q a v = ∫ t, directFn p i j q a v t ∂window w
  left : armOK p (K 0) (K 1)
  right : armOK p (K 2) (K 3)
  restored : Evaluates (atEnds p K s) (rect p K s)
  physical : ∃ L : Wave,
    (∀ᶠ e in pos0,
      (∀ x, 0<x → Tendsto (fun y => raw p K s e x y + atEnds p K s e x) atBot
        (𝓝 (stage p K s e x))) ∧
      Tendsto (stage p K s e) pos0 (𝓝 (L e))) ∧
    Tendsto L pos0 (𝓝 (read p K s))


variable {k l : ℝ} {X : ℝ → Mom}
  {P : Bool → Wave} (hp : Physical p P) (ha : p.α ≠ 0)

include hp ha in
theorem arm {i j : ℝ → Vec} {r : Vec} (hk : 0<k)
    (hi : Tendsto (fun s => mag (i s)) pos0 (𝓝 k))
    (hj : Tendsto (fun s => mag (j s)) pos0 (𝓝 k))
    (hs : Tendsto (fun s => mag (i s + j s)) pos0 (𝓝 0)) (hr : mag r = k) :
    (∀ᶠ s in pos0, armOK p (i s) (j s)) ∧
    GeneralSew.Converges p r (fun s => side p (i s) (j s)) := by
  have f := branch hp ha hk hi hj hs hr
  refine ⟨?_,fun q a u => (f q a u).2⟩
  simp only [armOK,eventually_all]
  intro q a u
  filter_upwards [(f q a u).1,(compare_both hp ha hk hi hj q a (index p.m u)).1,
    (compare_both hp ha hk hj hi q a (index p.m u)).1] with t h b c
  exact ⟨h,b.1,b.2,c⟩

variable {g : Action.Grad} {pot f v : Wave} (h : EOM p g pot f v)
  (bg : f 0 = p.BG) (hk : 0<k) (hl : 0<l) (path : Path k l X)

include h bg hk hl path in
theorem fixed (left : ∀ᶠ s in pos0, armOK p (X s 0) (X s 1))
    (right : ∀ᶠ s in pos0, armOK p (X s 2) (X s 3)) :
    (∀ᶠ s in pos0, Fixed p (X s) s) ∧
    Tendsto (fun s => GeneralDiff.value p (X s) s) pos0 (𝓝 0) := by
  obtain ⟨d,D,hd,hD,c⟩ := path.band hk hl
  obtain ⟨a,b⟩ := GeneralDiff.ready p hd hD X c
  refine ⟨?_,b⟩
  filter_upwards [a,c,path.physical,left,right,self_mem_nhdsWithin] with t u cfg m L R ht
  have S (w : Cutoffs) : GeneralDyson.Readout w p p.BG (X t) t :=
    bg ▸ GeneralDyson.read w h hd cfg ht m.2
  have ev := atEnds_eval (K:=X t) t L R
  refine ⟨S,fun w => (S w).selected.symm.trans (split w p hd cfg ht),?_,L,R,ev,?_⟩
  · intro w i j q a v
    have z := decompose w p q a v i j
    exact ⟨by rw [decomposition]; rfl, z.2.1 i j,z.2.2⟩
  obtain ⟨A,F,B⟩ := ev
  refine ⟨fun e => GeneralDiff.late p (X t) t e + A e,?_,u.2.add B⟩
  filter_upwards [u.1,self_mem_nhdsWithin] with e he small
  refine ⟨fun x hx => ?_,he.2.add (F e small)⟩
  apply ((he.1 x hx).add_const (atEnds p (X t) t e x)).congr
  intro y
  rw [raw, Sample.error,(S _).regulated cfg m.2 e]

end MWZ.General
