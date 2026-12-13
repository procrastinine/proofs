module

public import Squeezing.GraphEnergyRadialStatic

@[expose] public section

/-!
# Uniform estimates for the first two moments with a diagonal test
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField HybridGibbs Sharp
variable {P : Mat N} {u v c m : ℝ}
  {b : OrthonormalBasis ι ℂ (Space N)} {g : ι → ℝ}

theorem regular_square (h : Regular P 0) (hn : 0 < N) :
    P^2 = (P-uniform N)^2 + uniform N := by
  have hh := h.gap hn (by norm_num)
  have he : P = (P-uniform N) + uniform N := by abel
  conv_lhs => rw [he,sq,add_mul,mul_add,mul_add,hh.zero_left,hh.zero_right,
    uniform_square hn,add_zero,zero_add,←sq]

theorem inPlane_add (P T : Mat N) : inPlane (P+T) = inPlane P + inPlane T := by
  rw [inPlane,inPlane,inPlane,component_add,component_add]
  abel

theorem inPlane_sq (h : Regular P 0) (hn : 0 < N) (w : Space N) :
    expval (inPlane (P^2)) w - expval (inPlane P) w =
      expval (inPlane ((P-uniform N)^2)) w - expval (inPlane (P-uniform N)) w := by
  have he : inPlane P = inPlane (P-uniform N) + inPlane (uniform N) := by
    rw [←inPlane_add,sub_add_cancel]
  rw [regular_square h hn,inPlane_add,he,form_add,form_add]
  ring

theorem loss_controls (h : Regular P 0) (hn : 0 < N) (w : Space N) :
    |expval (inPlane (P^2)) w - expval (inPlane P) w| +
      |expval (component Z P) w| ≤ energyLoss P w := by
  have hs := psd_square (h.symm.sub (uniform_symm _))
  have he : component Z P = component Z (P-uniform N) + component Z (uniform N) := by
    rw [←component_add,sub_add_cancel]
  rw [inPlane_sq h hn,he,form_add]
  refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_
  have hx : 0 ≤ expval (inPlane ((P-uniform N)^2)) w := by
    rw [inPlane,form_add]
    exact add_nonneg (component_nonneg x_axis hs w) (component_nonneg y_axis hs w)
  rw [abs_of_nonneg hx,abs_of_nonneg (component_nonneg z_axis (uniform_psd hn) w),
    energyLoss,Sharp.fields,V,form_add]
  change _ ≤ expval (inPlane ((P-uniform N)^2)) w + _ + _ + _ + _
  linarith only [component_nonneg z_axis hs w]

theorem generator_eval (P : Mat N) (u v : ℝ) (w : Space N) :
    expval (coupling P u v) w = u * expval (inPlane P) w + v * expval (component Z P) w := by
  rw [generator,plane,inPlane,form_add,expval_rsmul,expval_rsmul]

private theorem scaled_error {x y z l r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hj : v ≤ u)
    (he : |x|+|y| ≤ l) (hz : |z| ≤ r/8) :
    |u^2*x-u*v*y+4*u^2*z| ≤ u^2*(l+r/2) := by
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add_left (abs_sub _ _) _).trans ?_
  rw [abs_mul _ x,abs_mul _ y,abs_mul _ z,abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (mul_nonneg hu hv),abs_of_nonneg (show 0 ≤ 4*u^2 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg u),
    mul_le_mul_of_nonneg_left hz (sq_nonneg u),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hu) (abs_nonneg y)]

variable [Nonempty ι]

theorem second_error (h : Regular P 0) (hn : 0 < N) (hu : 0 ≤ u) (hv : 0 ≤ v) (hj : v ≤ u)
    (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i) (i : ι) :
    |(∑ j, transition b g i j * gap g i j^2) - u * law g (-1) i * g i| ≤
      u^2 * law g (-1) i * (energyLoss P (b i) + frob P / 2) := by
  have hx := scaled_error hu hv hj (loss_controls h hn (b i)) (second_residue h _ (b.norm_eq_one i))
  rw [second_row h he,←level_expval _ _ _ (b.norm_eq_one i) (he i),generator_eval]
  have ha := mul_le_mul_of_nonneg_left hx (law_pos g (-1) i).le
  rw [←abs_of_nonneg (law_pos g (-1) i).le,←abs_mul] at ha
  rw [abs_of_nonneg (law_pos g (-1) i).le] at ha
  rw [inPlane,form_add] at ha
  convert ha using 1
  · congr 1
    ring
  ring

theorem StaticEstimate.second_total {R : ℝ} (e : StaticEstimate P u v c b g R) :
    ∑ i, |(∑ j, transition b g i j * gap g i j^2) - u * law g (-1) i * g i| ≤
      u^2 * ((allowance u v c + 1/2) * R) := by
  have hcopy := e
  obtain ⟨h,hn,hu,hv,hj,he,_,_⟩ := hcopy
  refine (Finset.sum_le_sum fun i _ => second_error h hn hu.le hv hj.le he i).trans ?_
  simp only [mul_assoc,←Finset.mul_sum,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,
    sum_law,one_mul]
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg u)
  linarith only [e.error,e.scale]

omit [Nonempty ι] in
theorem bounded_test {f d : ι → ℝ} {L : ℝ} (hf : ∀ i, |f i| ≤ L) :
    |∑ i, d i * f i| ≤ (∑ i, |d i|) * L := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

theorem StaticEstimate.second {R : ℝ} (e : StaticEstimate P u v c b g R)
    {f : ι → ℝ} {L : ℝ} (hf : ∀ i, |f i| ≤ L) :
    |(∑ i, ∑ j, transition b g i j * gap g i j^2 * f i) -
      u * ∑ i, law g (-1) i * g i * f i| ≤
      u^2 * ((allowance u v c + 1/2) * R) * L := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hm' := (bounded_test hf).trans (mul_le_mul_of_nonneg_right
    (e.second_total) ((abs_nonneg _).trans (hf i)))
  simpa only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc] using hm'

theorem second (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 ≤ v) (hj : v < u) (hm : Phase u m)
    (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i)
    {f : ι → ℝ} {L : ℝ} (hf : ∀ i, |f i| ≤ L) :
    |(∑ i, ∑ j, transition b g i j * gap g i j^2 * f i) -
      u * ∑ i, law g (-1) i * g i * f i| ≤
      u^2 * ((allowance u v c + 1/2) * rate P) * L :=
  (static_estimate h hg hn hc hu hv hj hm he).second hf

theorem StaticEstimate.first_total {R : ℝ} (e : StaticEstimate P u v c b g R) :
    ∑ i, |law g (-1) i * g i - law g (-1) i * expval (plane P u) (b i)| ≤
      v * (allowance u v c * R) := by
  have hcopy := e
  obtain ⟨h,hn,hu,hv,hj,he,_,_⟩ := hcopy
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (e.error) hv)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←mul_sub,←level_expval _ _ _ (b.norm_eq_one i) (he i),generator,form_add,
    expval_rsmul,add_sub_cancel_left,abs_mul,abs_of_nonneg (law_pos g (-1) i).le,
    abs_mul,abs_of_nonneg hv,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (axial_loss h hn (b i)) (law_pos g (-1) i).le) hv

theorem StaticEstimate.first_test {R : ℝ} (e : StaticEstimate P u v c b g R)
    {f : ι → ℝ} {L : ℝ} (hf : ∀ i, |f i| ≤ L) :
    |(∑ i, law g (-1) i * g i * f i) -
      (∑ i, law g (-1) i * expval (plane P u) (b i) * f i)| ≤
      v * (allowance u v c * R) * L := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hm' := (bounded_test hf).trans (mul_le_mul_of_nonneg_right
    (e.first_total) ((abs_nonneg _).trans (hf i)))
  simpa only [sub_mul,Finset.sum_sub_distrib] using hm'

theorem first_test (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 ≤ v) (hj : v < u) (hm : Phase u m)
    (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i)
    {f : ι → ℝ} {L : ℝ} (hf : ∀ i, |f i| ≤ L) :
    |(∑ i, law g (-1) i * g i * f i) -
      (∑ i, law g (-1) i * expval (plane P u) (b i) * f i)| ≤
      v * (allowance u v c * rate P) * L :=
  (static_estimate h hg hn hc hu hv hj hm he).first_test hf


end Squeezing.GraphEnergy.Radial
