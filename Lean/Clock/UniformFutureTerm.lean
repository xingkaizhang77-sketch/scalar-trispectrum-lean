module
public import Clock.UniformFuture
/-! Polynomial cancellation in the combined surface at either endpoint. -/
open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn

private lemma algebra (p q s b z S U V X Y : ℂ) (hs : s^2=1) (hb : b ≠ 0) :
    (U*(z*S/b*((1+I*p*(s*b))*X*((1+I*q*(s*b))*Y))+
      S*(p^2*b*X*((1+I*q*(s*b))*Y)+(1+I*p*(s*b))*X*(q^2*b*Y)))-
      V*S*((1+I*p*(s*b))*X*((1+I*q*(s*b))*Y)))/b^2 +
      p*q*(S*(s*b)^2*X*Y*(U*(z+2-I*(p+q)*(s*b))-b*V)/b^3) =
    (U*(z*S/b*((1+I*(p+q)*(s*b))*(X*Y))+S*((p+q)^2*b*(X*Y)))-
      V*S*((1+I*(p+q)*(s*b))*(X*Y)))/b^2 := by
  field_simp
  ring_nf
  simp only [I_sq,hs,show s^3=s by rw [show s^3=s^2*s by ring,hs,one_mul]]
  ring

lemma term_eq {z t : ℂ} {p q r : ℝ} (A : Sample z t p q r) (x b : ℝ) (hb : b < 0) :
    let f := light x A.s (A.j*A.k) A.sign
    upperTerm (A.atSum x) b = flux z A.w.S f.f f.v A.G.f A.G.v b := by
  intro f
  have e : plane x A.s (A.j*A.k) b =
      plane (x-q) A.s A.j b * plane q A.s A.k b := by
    unfold plane
    rw [mul_mul_mul_comm _ _ A.k,← exp_add,ofReal_sub]
    ring_nf
  simp only [upperTerm,flux,Sample.concomitant,Sample.weight,Sample.logSlope,Sample.E,
    Sample.F,Sample.V,Sample.W,dp,dprod,f,light,Pi.mul_apply,Sample.atSum,e,Nat.cast_ofNat]
  convert algebra (↑(x-q:ℝ)) q A.s b z (A.w.S b) (A.G.f b) (A.G.v b)
    (plane (x-q) A.s A.j b) (plane q A.s A.k b) A.sign (ofReal_ne_zero.mpr hb.ne) using 1
  all_goals simp only [ofReal_sub,sub_add_cancel,Sample.G,Sample.U]
end Clock.Bulk.SK
