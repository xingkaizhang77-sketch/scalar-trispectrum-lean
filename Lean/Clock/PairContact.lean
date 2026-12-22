module
public import Clock.PairFlux
public import Clock.ContactSurface
public import Clock.SurfaceAssembly
public import Clock.ShiftWindow
/-! The remaining two equal-pair coefficients in (A.21). Both light
fields have momentum r. For derivative mixing, use the shifted solution
and include its local insertion before summing the placements. -/
open Complex Filter MeasureTheory Set
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Bulk.SK.PairFlux
open InIn

variable {r m l : ℝ}

def contraction (A : Sample (Δ m) (ix l) r r r) :=
  A.w.avg (cross A.U A.U (-A.U.k^2))

def insertion (A : Sample (Δ m) (ix l) r r r) :=
  A.w.avg (vel (dp A.U A.U))

def localSurface (A : Sample (Δ m) (ix l) r r r) :=
  A.w.surf (A.U.f*A.U.f)

def crossSurface (A : Sample (Δ m) (ix l) r r r) :=
  Bulk.surface A.w (A.U.f*A.U.f) (dp A.U A.U)

lemma contact_identity (A : Sample (Δ m) (ix l) r r r) :
    contraction A + crossSurface A = current (Δ m) (ix l) (direct A) :=
  closed_avg A.w (Bulk.pair A.U A.U rfl)

lemma insertion_identity (A : Sample (Δ m) (ix l) r r r) :
    insertion A - localSurface A = move (Δ m) (ix l) (direct A) :=
  ibp A.w (cdp A.U A.U) (Bulk.pair A.U A.U rfl).first

def shiftedIntegral (d h : ℂ) (hh : h*(3-Δ m-ix l)*(Δ m-ix l)=1)
    (A : Sample (Δ m) (ix l) r r r) :=
  let G := shiftSol A.w A.U A.G d l h rfl hh
  ∫ t in A.w.a..A.w.b, lhs A.w.S A.U.v G.f t

/-- Subtract the bare mixing to isolate the extra derivative vertex. -/
def extraMix (d h : ℂ) (hh : h*(3-Δ m-ix l)*(Δ m-ix l)=1)
    (A : Sample (Δ m) (ix l) r r r) := shiftedIntegral d h hh A - mixed A

theorem shift_identity (d h : ℂ) (hh : h*(3-Δ m-ix l)*(Δ m-ix l)=1)
    (A : Sample (Δ m) (ix l) r r r) :
    extraMix d h hh A = -d*mixed A + (-I*d*h/2)*insertion A := by
  have i : IntervalIntegrable (lhs A.w.S A.U.v A.G.f) volume A.w.a A.w.b := by
    have k : Bulk.Reg (fun x : ℝ => -1/(x:ℂ)) :=
      continuousOn_const.div continuous_ofReal.continuousOn
        (fun _ hx => ofReal_ne_zero.mpr (mem_Iio.mp hx).ne)
    exact (((((k.pow 3).mul A.w.cs).mul A.U.cv).mul A.G.cont).mono A.w.neg).intervalIntegrable
  have j := A.w.int (cvel (cdp A.U A.U))
  unfold extraMix
  rw [sub_eq_iff_eq_add,add_right_comm,← add_one_mul]
  unfold mixed insertion Window.avg
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (i.const_mul _) (j.const_mul _)]
  apply intervalIntegral.integral_congr
  intro x hx
  have n := ofReal_ne_zero.mpr (mem_Iio.mp (A.w.neg hx)).ne
  simp only [lhs,shiftSol,shifted,rhs,dp,dprod,vel,Pi.smul_apply,smul_eq_mul,
    Pi.add_apply,Pi.mul_apply]
  field_simp
  ring

private lemma combine {L : Kernel r (Δ m)} {f g h : Sample (Δ m) (ix l) r r r → ℂ}
    {x y : ℂ} (u : Reads (stripped l L f) x) (v : Reads (stripped l L g) y)
    (a b : ℂ) (e : ∀ A, h A = a*f A + b*g A) :
    Reads (stripped l L h) (a*x+b*y) := by
  convert (u.scale a).add (v.scale b) using 1
  ext c : 1
  simp only [stripped,pair,e,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable (l : ℝ) (V : Vacuum r m)

private theorem surfaces :
    Reads (stripped l V.kernel localSurface) 0 ∧ Reads (stripped l V.kernel crossSurface) 0 := by
  obtain ⟨a,_,b⟩ := pair_surfaces_of_pos l m r V.pos
  have c := a.scale (4*(r:ℂ)^6)
  have d := b.scale (4*(r:ℂ)^6)
  rw [mul_zero] at c d
  exact ⟨c,d⟩

theorem read_contraction :
    Reads (stripped l V.kernel contraction) (current (Δ m) (ix l) (contact (l+m) r)) := by
  have f := combine (h := contraction) (read_direct l V) (surfaces l V).2
    (current (Δ m) (ix l) 1) (-1) (fun A => by
      rw [eq_sub_iff_add_eq.mpr (contact_identity A)]
      unfold current move
      ring)
  convert f using 1
  unfold current move
  ring

theorem read_insertion :
    Reads (stripped l V.kernel insertion) (move (Δ m) (ix l) (contact (l+m) r)) := by
  have f := combine (h := insertion) (read_direct l V) (surfaces l V).1
    (move (Δ m) (ix l) 1) 1 (fun A => by
      rw [sub_eq_iff_eq_add.mp (insertion_identity A)]
      unfold move
      ring)
  convert f using 1
  unfold move
  ring

theorem read_C (d h : ℂ) :
    Reads (fun c => -Bulk.quartic d*h*stripped l V.kernel contraction c)
      (Clock.C d (ix l) (Δ m) h * contact (l+m) r) := by
  convert (read_contraction l V).scale (-Bulk.quartic d*h) using 1
  unfold Clock.C Bulk.quartic current move
  ring

theorem read_M (hm : m ≠ 0) (d : ℂ) :
    Reads (fun c => -Bulk.cubic d l *
      (stripped l V.kernel mixed c + stripped l V.kernel mixed c))
      (Clock.M d (ix l) (Δ m) * contact (l+m) r) :=
  read_diagram l V (SK.boundary l r r V hm) d

theorem read_N (hm : m ≠ 0) (d h : ℂ) (hh : h*(3-Δ m-ix l)*(Δ m-ix l)=1) :
    Reads (fun c => -Bulk.cubic d l *
      (stripped l V.kernel (extraMix d h hh) c + stripped l V.kernel (extraMix d h hh) c))
      (Clock.N d (ix l) (Δ m) h * contact (l+m) r) := by
  have f := combine (h := extraMix d h hh)
    (read_mixed l V (SK.boundary l r r V hm)) (read_insertion l V)
    (-d) (-I*d*h/2) (shift_identity d h hh)
  convert (f.add f).scale (-Bulk.cubic d l) using 1
  unfold Clock.N Bulk.cubic move pinch
  unfold ix at hh ⊢
  field_simp [delta_ne m]
  linear_combination -2*d^2*l*contact (l+m) r*hh

/-- The complete folded hard vertex after the shift of the mixed field.
The two copies are the two equal choices of the leg carrying the mixing. -/
def hardVertex (d h : ℂ) (hh : h*(3-Δ m-ix l)*(Δ m-ix l)=1) (c : Cutoffs) :=
  let q := stripped l V.kernel direct c
  let j := stripped l V.kernel contraction c
  let a := stripped l V.kernel (shiftedIntegral d h hh) c
  q - Bulk.quartic d*h*j - Bulk.cubic d l*(a+a)

theorem read_vertex (hm : m ≠ 0) (d h : ℂ) (hh : h*(3-Δ m-ix l)*(Δ m-ix l)=1) :
    Reads (hardVertex l V d h hh) (Clock.V d (ix l) (Δ m) * contact (l+m) r) := by
  have ht : Δ m-ix l ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  rw [← Clock.vertex_eq d (delta_ne m) ht hh]
  convert (((read_direct l V).add (read_C l V d h)).add (read_M l V hm d)).add
    (read_N l V hm d h hh) using 1
  · ext c : 1
    simp only [hardVertex,Pi.add_apply,stripped,pair,Pi.smul_apply,smul_eq_mul,extraMix]
    ring
  · unfold Clock.vertex
    ring

end Clock.Bulk.SK.PairFlux
