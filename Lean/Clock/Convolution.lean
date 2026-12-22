module
public import Clock.Green

/-! The contour-ordered convolution, split at the open time x.
An opposite-branch integral contributes a homogeneous solution. Its
coefficient is included in the two arbitrary constants A,B below.
Normalize u'v-v'u=x² by absorbing the Wronskian phase into one solution. -/
open Set MeasureTheory
@[expose] public noncomputable section
namespace Clock.InIn
def potential (k z : ℂ) (x : ℝ) := (k*x)^2+z*(3-z)
structure Free (k z : ℂ) (u du : Wave) : Prop where
  d : ∀ x : ℝ, x < 0 → HasDerivAt u (du x) x
  dd : ∀ x : ℝ, x < 0 → HasDerivAt du
    ((2*x*du x-potential k z x*u x)/(x:ℂ)^2) x
def density (v F : Wave) (x : ℝ) := v x * F x/(x:ℂ)^4
def left (a : ℝ) (A : ℂ) (v F : Wave) (x : ℝ) := A + ∫ t in a..x, density v F t
def right (b : ℝ) (B : ℂ) (u F : Wave) (x : ℝ) := B + ∫ t in x..b, density u F t
def combine (u v R T : Wave) (x : ℝ) := u x*R x+v x*T x

variable {k z : ℂ} {u du v dv F : Wave}
lemma density_cont (hu : Free k z u du) (hF : ContinuousOn F (Iio 0)) :
    ContinuousOn (density u F) (Iio 0) := by
  have h : ContinuousOn u (Iio 0) := fun x hx => (hu.d x hx).continuousAt.continuousWithinAt
  exact (h.mul hF).div (Complex.continuous_ofReal.pow 4).continuousOn fun x hx =>
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mem_Iio.mp hx).ne)

lemma negInterval {a b : ℝ} (ha : a < 0) (hb : b < 0) : uIcc a b ⊆ Iio 0 :=
  fun _ hx => lt_of_le_of_lt hx.2 (max_lt ha hb)

lemma convolution {a b : ℝ} (ha : a < 0) (hb : b < 0)
    (hu : Free k z u du) (hv : Free k z v dv)
    (hw : ∀ x : ℝ, x < 0 → du x*v x-dv x*u x = (x:ℂ)^2)
    (hF : ContinuousOn F (Iio 0)) (A B : ℂ) (x : ℝ) (hx : x < 0) :
    let L := left a A v F
    let R := right b B u F
    let G := combine u v L R
    let G' := combine du dv L R
    HasDerivAt G (G' x) x ∧ HasDerivAt G'
      ((F x+2*x*G' x-potential k z x*G x)/(x:ℂ)^2) x := by
  intro L R G G'
  have cv := density_cont hv hF
  have cu := density_cont hu hF
  have dl : HasDerivAt L (density v F x) x :=
    (intervalIntegral.integral_hasDerivAt_right ((cv.mono (negInterval ha hx)).intervalIntegrable)
      (cv.stronglyMeasurableAtFilter isOpen_Iio x hx) (cv.continuousAt (Iio_mem_nhds hx))).const_add A
  have dr : HasDerivAt R (-density u F x) x :=
    (intervalIntegral.integral_hasDerivAt_left ((cu.mono (negInterval hx hb)).intervalIntegrable)
      (cu.stronglyMeasurableAtFilter isOpen_Iio x hx) (cu.continuousAt (Iio_mem_nhds hx))).const_add B
  constructor
  · apply (((hu.d x hx).mul dl).add ((hv.d x hx).mul dr)).congr_deriv
    unfold G' combine density
    ring
  · apply (((hu.dd x hx).mul dl).add ((hv.dd x hx).mul dr)).congr_deriv
    have hn := Complex.ofReal_ne_zero.mpr hx.ne
    unfold G G' combine density
    field_simp
    linear_combination F x * hw x hx

/-- (3.22) through (3.25) for a source F, including the endpoint flux. -/
lemma reduce {a b : ℝ} (ha : a < 0) (hb : b < 0)
    (hu : Free k z u du) (hv : Free k z v dv)
    (hw : ∀ x : ℝ, x < 0 → du x*v x-dv x*u x = (x:ℂ)^2)
    (hF : ContinuousOn F (Iio 0)) (A B : ℂ) (S K K' : Wave)
    (hs : ∀ x ∈ uIcc a b, HasDerivAt S (z*S x/x) x) (hk : Free k 0 K K') :
    let L := left a A v F
    let R := right b B u F
    let G := combine u v L R
    let G' := combine du dv L R
    (-2*z)*(∫ x in a..b, lhs S K' G x) = (∫ x in a..b, rhs S K F x) +
      (flux z S K K' G G' b - flux z S K K' G G' a) := by
  have h := negInterval ha hb
  have e := convolution ha hb hu hv hw hF A B
  apply green (k := k)
  exact ⟨fun x hx => Complex.ofReal_ne_zero.mpr (mem_Iio.mp (h hx)).ne, hs,
    fun x hx => hk.d x (h hx),fun x hx => (e x (h hx)).1,
    fun x hx => by simpa [potential] using hk.dd x (h hx),
    fun x hx => (e x (h hx)).2, hF.mono h⟩
end Clock.InIn
