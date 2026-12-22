module
public import Clock.HardTailReduction
/-! The future endpoint of every adjoint moment of order at least two
vanishes separately on the two branches for any fixed past cutoff. -/
open Complex Filter Asymptotics Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK

private lemma vanishing (p q m : ℝ) (s : ℂ) (j : ℕ) {U V : Wave}
    (u : bounded U) (v : bounded (logDeriv V)) :
    Tendsto (fun x : ℝ =>
      power (Δ m) x * (s*x)^(j+2) * plane p s (extNorm p) x * plane q s (extNorm q) x *
      (U x * (Δ m + ↑(j+2:ℕ) - I*((p:ℂ)+q)*(s*x)) - x*V x)/(x:ℂ)^3) future (𝓝 0) := by
  let f : Wave := fun x => (s*x)^j*s^2 * plane p s (extNorm p) x * plane q s (extNorm q) x
  let g : Wave := fun x => Δ m + ↑(j+2:ℕ) - I*((p:ℂ)+q)*(s*x)
  have cf : Continuous f := by unfold f plane; fun_prop
  have cg : Continuous g := by unfold g;fun_prop
  have F : bounded f := ((cf.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have G : bounded g := ((cg.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have w : bounded (fun x => U x*g x) := by simpa using u.mul G
  have x2 : quad (fun x => (x:ℂ)^2) := by
    apply IsBigO.of_bound 1
    exact .of_forall fun x => by simp
  apply (quad.decay ((x2.times F).times (w.sub v)) m).congr'
  filter_upwards with x
  simp only [logDeriv,f,g,pow_add,mul_pow]
  ring

variable (l p q : ℝ) {r m : ℝ} (L : Kernel r (Δ m))

def upperMoment (a : ℝ) (ha : a < 0) (k : ℕ) (b : ℝ) : ℂ :=
  if hb : b < 0 then
    (plus l p q L ⟨a,b,ha,hb⟩).concomitant k b -
    (minus l p q L ⟨a,b,ha,hb⟩).concomitant k b
  else 0

theorem upperMoment_zero (hm : m ≠ 0) (a : ℝ) (ha : a < 0) (j : ℕ) :
    Tendsto (upperMoment l p q L a ha (j+2)) future (𝓝 0) := by
  obtain ⟨hu,hv⟩ := junction_bound L hm (bounded_charge a l r (-1) (by norm_num))
    (bounded_charge a l r 1 (by norm_num))
  have h := (vanishing p q m (-1) j (hu.bound ha) (hv.bound ha)).sub
    (vanishing p q m 1 j (hu.bound ha) (hv.bound ha))
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb' := mem_Iio.mp hb
  let c : Cutoffs := ⟨a,b,ha,hb'⟩
  let A := plus l p q L c
  let B := minus l p q L c
  have e : A.G.f b = junction L (phaseSource l r (-1) (by norm_num))
      (phaseSource l r 1 (by norm_num)) a L.u L.v b ∧ B.G.f b = A.G.f b ∧
      A.G.v b = junction L (phaseSource l r (-1) (by norm_num))
      (phaseSource l r 1 (by norm_num)) a L.du L.dv b ∧ B.G.v b = A.G.v b :=
    glue (c.window l m) L (phaseSource l r (-1) (by norm_num)) (phaseSource l r 1 (by norm_num))
      (ccharge (c.window l m) A.U) (ccharge (c.window l m) B.U)
  rw [upperMoment,dite_eq_left hb']
  change _ = A.concomitant (j+2) b - B.concomitant (j+2) b
  unfold Sample.concomitant
  rw [e.2.1,e.2.2.2,e.1,e.2.2.1]
  rfl

def initialMoment (c : Cutoffs) (k : ℕ) :=
  (plus l p q L c).concomitant k c.a - (minus l p q L c).concomitant k c.a

theorem edge₂_eq (c : Cutoffs) :
    extract l p q L c Sample.edge₂ = 8*((p:ℂ)*q*r)^2*
      (initialMoment l p q L c 2 - upperMoment l p q L c.a c.ha 2 c.b) := by
  rw [upperMoment,dite_eq_left c.hb]
  let A := plus l p q L c
  let B := minus l p q L c
  change 8*((p:ℂ)*q*r)^2*((B.concomitant 2 c.b-B.concomitant 2 c.a)-
    (A.concomitant 2 c.b-A.concomitant 2 c.a)) =
    8*((p:ℂ)*q*r)^2*((A.concomitant 2 c.a-B.concomitant 2 c.a)-
      (A.concomitant 2 c.b-B.concomitant 2 c.b))
  ring

end Clock.Bulk.SK
