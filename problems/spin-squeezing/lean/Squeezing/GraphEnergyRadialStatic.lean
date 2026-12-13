module

public import Squeezing.GraphEnergyRadialDiagonal

@[expose] public section

/-!
# An explicit uniform estimate for the diagonal errors
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField HybridGibbs Sharp Layer.Thermal
variable {P : Mat N} {u v c a s t m : ℝ}
  {b : OrthonormalBasis ι ℂ (Space N)} {g : ι → ℝ}

def inPlane (P : Mat N) : Op N := component X P + component Y P

def energyLoss (P : Mat N) (w : Space N) :=
  expval (Sharp.fields P) w + expval (component Z (uniform N)) w +
    |expval (inPlane (P-uniform N)) w| + |expval (component Z (P-uniform N)) w|

theorem fields_nonneg (h : Regular P 0) (w : Space N) :
    0 ≤ expval (Sharp.fields P) w := by
  have hs := psd_square (h.symm.sub (uniform_symm _))
  rw [Sharp.fields,evaluate]
  exact add_nonneg (add_nonneg (component_nonneg x_axis hs w)
    (component_nonneg y_axis hs w)) (component_nonneg z_axis hs w)

theorem loss_nonneg (h : Regular P 0) (hn : 0 < N) (w : Space N) :
    0 ≤ energyLoss P w :=
  add_nonneg (add_nonneg (add_nonneg (fields_nonneg h w)
    (component_nonneg z_axis (uniform_psd hn) w)) (abs_nonneg _)) (abs_nonneg _)

theorem axial_loss (h : Regular P 0) (hn : 0 < N) (w : Space N) :
    |expval (component Z P) w| ≤ energyLoss P w := by
  have he : component Z P = component Z (P-uniform N) + component Z (uniform N) := by
    rw [←component_add,sub_add_cancel]
  rw [he,form_add,energyLoss]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (component_nonneg z_axis (uniform_psd hn) w)]
  linarith only [fields_nonneg h w,abs_nonneg (expval (inPlane (P-uniform N)) w)]

theorem xy_source (P : Mat N) (t : ℝ) :
    coupling P t 0 = (t:ℂ) • inPlane P := by
  rw [generator,Complex.ofReal_zero,zero_scale_op,add_zero]
  rfl

theorem z_source (P : Mat N) (t : ℝ) :
    coupling P 0 t = (t:ℂ) • component Z P := by
  rw [generator,plane,Complex.ofReal_zero,zero_scale_op,zero_add]

theorem z_symm (P : Mat N) : (component Z P).toLinearMap.IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (component_star z_axis P)

theorem xy_symm (P : Mat N) : (inPlane P).toLinearMap.IsSymmetric :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (component_star x_axis P)).add
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (component_star y_axis P))

def allowance (u v c : ℝ) :=
  price u c / width u c + price u c / (u-v) + 2*((price u c + Real.log 2) / width u c)

/-- The finite transition estimates use the Gibbs error of the centered
spatial fields and the Frobenius square through a single real bound. -/
structure StaticEstimate (P : Mat N) (u v c : ℝ)
    (b : OrthonormalBasis ι ℂ (Space N)) (g : ι → ℝ) (R : ℝ) : Prop where
  regular : Regular P 0
  size : 0 < N
  positive : 0 < u
  nonneg : 0 ≤ v
  easy : v < u
  eigen : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i
  scale : 1 + frob P ≤ R
  error : ∑ i, law g (-1) i * energyLoss P (b i) ≤ allowance u v c * R

theorem StaticEstimate.one {R : ℝ} (e : StaticEstimate P u v c b g R) : 1 ≤ R :=
  (le_add_of_nonneg_right (frob_nonneg _)).trans e.scale

variable [Nonempty ι]

theorem static_bound (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 ≤ v) (hj : v < u) (hm : Phase u m)
    (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i) :
    ∑ i, law g (-1) i * energyLoss P (b i) ≤ allowance u v c * rate P := by
  have hw := width_pos hu hc
  have h₀ : |(0:ℝ)| ≤ width u c := by rw [abs_zero]; exact hw.le
  have hp : |width u c| ≤ width u c := by rw [abs_of_pos hw]
  have hn' : |-width u c| ≤ width u c := by rw [abs_neg]; exact hp
  have hh := diagonal_mean h hm he (V_symmetric _ _ _) hw
    (field_cap h hg hn hc hu hv hj.le hm)
  have hq := diagonal_mean h hm he (z_symm _) (sub_pos.mpr hj)
    (charge_cap h hg hn hc hu hv hj.le hm)
  have hz (t : ℝ) (ht : |t| ≤ width u c) := centered_cap h hg hn hc hu hv hj.le hm h₀ ht
  have hx (t : ℝ) (ht : |t| ≤ width u c) := centered_cap h hg hn hc hu hv hj.le hm ht h₀
  simp only [z_source] at hz
  simp only [xy_source] at hx
  have ha := diagonal_abs h hm he (z_symm _) hw (hz _ hp) (hz _ hn')
  have hb := diagonal_abs h hm he (xy_symm _) hw (hx _ hp) (hx _ hn')
  simp only [energyLoss,mul_add,Finset.sum_add_distrib]
  refine (add_le_add (add_le_add (add_le_add hh hq) hb) ha).trans ?_
  have he' : Real.log 2 ≤ Real.log 2 * rate P :=
    le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) (rate_one hn P)
  have hdiv := div_le_div_of_nonneg_right he' hw.le
  rw [allowance]
  simp only [div_eq_mul_inv] at hdiv ⊢
  linarith only [hdiv]

theorem static_estimate (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 ≤ v) (hj : v < u) (hm : Phase u m)
    (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i) :
    StaticEstimate P u v c b g (rate P) :=
  ⟨h,hn,hu,hv,hj,he,(rate_bounds hn P).1,static_bound h hg hn hc hu hv hj hm he⟩


end Squeezing.GraphEnergy.Radial
