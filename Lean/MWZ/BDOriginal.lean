module
public import MWZ.BDMean
/-! The slope jumps from BOTH endpoints reduce to the second light
surface in pair_surfaces_of_pos. Take its SK difference before averaging. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge.Raw
variable (P : MWZ.Window.Model) {r m : ℝ} (w : Cutoffs) (V : Vacuum r m)
    (p : MWZ.Window.Vec)

def drv := coupled P * (P.l:ℂ)/2
def kfac := -I*conj P.BG/P.Λ/2
def ins (r m : ℝ) (s : Sign) :=
  (w.window P.l m).avg (vel (dp (leg r s) (leg r s)))
def surf (r m : ℝ) (s : Sign) :=
  (w.window P.l m).surf (vel (dp (leg r s) (leg r s)))

lemma light_eq (r m : ℝ) (s : Sign) :
    answer P w r m s =
      -scale P m * (drv P * ins P w r m s + kfac P * surf P w r m s) := by
  let U := leg r s
  have e : (w.window 0 m).mass (U.f * src P r s) = drv P * ins P w r m s := by
    rw [ins,Bulk.Window.avg,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [U,rhs,Cutoffs.window,leg,src,drive,drv,dp,InIn.dprod,vel,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h (x : ℝ) (hx : x < 0) : power (Δ m) x * (leg r s).f x * kick P r s x =
      kfac P * ((-1/(x:ℂ))^3*power (Δ m) x*power (ix P.l) x*vel (dp U U) x) := by
    simp only [U,kick,kfac,vel,dp,InIn.dprod]
    have nx := ofReal_ne_zero.mpr hx.ne
    field_simp
    ring
  dsimp only [answer]
  rw [e,h _ w.hb,h _ w.ha]
  simp only [surf,Bulk.Window.surf,Bulk.Window.edge,Cutoffs.window,U]
  ring

theorem reads_raw (hm : m ≠ 0) (hp : MWZ.Window.mag p = r) :
    Reads (fromAction P V p)
      (coupled P * (1/(P.Λ:ℂ)) * (factor (Δ m) P.c P.l *
      ((P.l:ℂ)*(3-Δ m-ix P.l)/(4*Δ m) * PairFlux.contact (P.l+m) r))) := by
  have a := (PairFlux.read_insertion P.l V).scale (-scale P m * drv P / P.Λ)
  have z : Reads (fun c => surf P c r m pos - surf P c r m neg) 0 :=
    (pair_surfaces_of_pos P.l m r V.pos).2.1
  have h := a.add (z.scale (-scale P m * kfac P / P.Λ * (4*(r:ℂ)^6)))
  rw [mul_zero,add_zero] at h
  have id : -scale P m * drv P / P.Λ * move (Δ m) (ix P.l) (PairFlux.contact (P.l+m) r) =
      coupled P * (1/(P.Λ:ℂ)) * (factor (Δ m) P.c P.l *
      ((P.l:ℂ)*(3-Δ m-ix P.l)/(4*Δ m) * PairFlux.contact (P.l+m) r)) := by
    unfold scale drv move
    ring
  rw [id] at h
  apply reads_window h
  intro b _
  have j : PairFlux.stripped P.l V.kernel PairFlux.insertion b =
      4*(r:ℂ)^6 * (ins P b r m pos - ins P b r m neg) := rfl
  rw [action_eval P b V p hm hp,coef,light_eq,light_eq]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,j]
  ring

def mixed (y : ℝ) (hn : y ≠ 0) :=
  readValue (fromAction P (BD.Schlafli.vacuum (show (0:ℝ)<1/2 by norm_num) hn) p)
theorem mixed_eq (hp : MWZ.Window.mag p = 1/2) (hl : P.l ≠ 0) (y : ℝ) (hn : y ≠ 0) :
    mixed P p y hn = actualMixed P y hn := by
  let H := BD.Schlafli.vacuum (show (0:ℝ)<1/2 by norm_num) hn
  have x := abel_eq (reads_raw P H p hn hp).2
  have u := abel_eq (raw_reads H hn P.c P.l (read_hard H hn P.c P.l hl)).2
  unfold mixed readValue actualMixed
  rw [x]
  change _ = _ * readValue (endpoint H P.c P.l)
  rw [readValue,u]

theorem all_hard (y : ℝ) (hp : MWZ.Window.mag p = 1/2) (hn : y ≠ 0)
    (ha : P.α ≠ 0) (hl : P.l ≠ 0) (hm : 0 < P.m) (hy : y^2=P.m^2) :
    readValue (fromDirectSK P p y) + (mixed P p y hn + mixed P p y hn) = rotRead P y := by
  rw [mixed_eq P p hp hl y hn]
  exact signed_hard_sum P p y hp hn ha hl hm hy
end MWZ.Original.Bridge.Raw
