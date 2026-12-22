module
public import Clock.ContactSurface

/-! The local part of the shifted line in graph (e).
On each branch its Green flux reduces to three contact surfaces. -/
open Complex
@[expose] public noncomputable section
namespace Clock.Bulk.SK

def shiftFlux {z t : ℂ} (w : Window z t) (U V W : Leg) :=
  w.edge (flux z w.S (V.f*W.f) (dp V W) (w.P*U.f) (rate w U))

lemma shiftFlux_eq {z t : ℂ} (w : Window z t) (U V W : Leg) :
    shiftFlux w U V W = (t-z)*w.surf (U.f*V.f*W.f) +
      w.surf (vel (triD U V W)) - 2*w.surf (vel U.v*V.f*W.f) := by
  have h (x : ℝ) (hx : x < 0) :
      flux z w.S (V.f*W.f) (dp V W) (w.P*U.f) (rate w U) x =
        (-1/(x:ℂ))^3*w.S x*w.P x*((t-z)*(U.f*V.f*W.f) x +
          vel (triD U V W) x-2*(vel U.v*V.f*W.f) x) := by
    have n := ofReal_ne_zero.mpr hx.ne
    simp only [flux,rate,vel,dp,triD,InIn.dprod,Pi.mul_apply]
    field_simp
    ring
  unfold shiftFlux Window.surf Window.edge
  rw [h w.b w.hb,h w.a w.ha]
  ring

/-- The local flux of the shifted r leg vanishes in the physical SK
difference, before adding the other two cyclic placements. -/
theorem shift_flux_zero (l m p q r : ℝ) (h : 0 < p+q+r) :
    let U := external r 1 (by norm_num)
    let V := external p 1 (by norm_num)
    let W := external q 1 (by norm_num)
    let U' := external r (-1) (by norm_num)
    let V' := external p (-1) (by norm_num)
    let W' := external q (-1) (by norm_num)
    Reads (fun c => shiftFlux (c.window l m) U V W - shiftFlux (c.window l m) U' V' W') 0 := by
  have hr : 0 < r+p+q := by linarith
  obtain ⟨a,b,_⟩ := triangle_surfaces_of_pos l m r p q hr
  have k := (((a.scale (ix l-Δ m)).add b).add ((slope_surface l m r p q hr).scale (-2)))
  simp only [mul_zero,add_zero] at k
  convert k using 1
  ext c : 1
  simp only [shiftFlux_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Clock.Bulk.SK
