module

public import Squeezing.VelocityMean
public import Squeezing.VelocityNested

@[expose] public section

/-!
# Energy cost of the real tilt and the optimizing rotation

The same nested commutator estimate is used twice. At a real source
the linear commutator is skew and has zero real expectation. An
imaginary source acting on the primitive B produces the desired
velocity as its linear term. Both errors are quadratic.
-/

noncomputable section
namespace Squeezing.Velocity
open GuardHilbert TowerIdentity ChainOperators Ward HybridGibbs Conjecture
  QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {H B D : Op N} {β R K L x t d : ℝ} {u : Space N}
  {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ}

theorem hermitian (h : H.toLinearMap.IsSymmetric) (s : B.toLinearMap.IsSymmetric) :
    (Complex.I • comm H B).toLinearMap.IsSymmetric := by
  intro u v
  change inner ℂ (Complex.I • comm H B u) v = inner ℂ u (Complex.I • comm H B v)
  rw [inner_smul_left,inner_smul_right,Complex.conj_I,skew_comm h s,neg_mul,mul_neg,neg_neg]

theorem skew_real (h : H.toLinearMap.IsSymmetric) (s : D.toLinearMap.IsSymmetric)
    (v : Space N) : expval (comm D H) v = 0 := by
  have ht := skew_comm s h v v
  have hr : (inner ℂ (comm D H v) v).re = expval (comm D H) v :=
    inner_re_symm (𝕜:=ℂ) _ _
  rw [ht,Complex.neg_re] at hr
  unfold expval at hr ⊢
  linarith only [hr]

theorem tilt_energy (h : H.toLinearMap.IsSymmetric) (s : D.toLinearMap.IsSymmetric)
    (w : Nested D H R L) (hr : 0 < R) (hl : 0 ≤ L)
    (hx : L*|x| ≤ R) (hu : H u = (d:ℂ) • u) :
    expval H (tilt D x u) ≤ (d+L^2*x^2/2)*‖tilt D x u‖^2 := by
  let z := ((x/2:ℝ):ℂ)
  let y := tilt D x u
  let F := expo D z * H * expo D (-z)
  have hz : ‖z‖ = |x|/2 := by
    unfold z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he : F y = (d:ℂ) • y := by
    change expo D z (H (expo D (-z) (expo D z u))) = _
    rw [inverse,hu,map_smul]
    rfl
  have ht := w.remainder hr hl (z:=z) (by rw [hz]; linarith only [hx])
  rw [hz] at ht
  have hm : |expval (F - (H+z • comm D H)) y| ≤ 2*L^2*(|x|/2)^2*‖y‖^2 :=
    (abs_form_bound _ y).trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
  have hw : expval (F - (H+z • comm D H)) y = d*‖y‖^2-expval H y := by
    have hz' : (inner ℂ y (comm D H y)).re = 0 := skew_real h s _
    rw [expval,sub_apply,add_apply,smul_apply,he,inner_sub_right,inner_add_right,
      inner_smul_right,inner_smul_right,Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul,
      norm_square,show z = ((x/2:ℝ):ℂ) from rfl,Complex.re_ofReal_mul,hz',mul_zero,add_zero]
    rfl
  rw [hw,div_pow,sq_abs] at hm
  change expval H y ≤ (d+L^2*x^2/2)*‖y‖^2
  linarith only [(abs_le.mp hm).1]

theorem turn_energy (s : B.toLinearMap.IsSymmetric) (w : Nested B H R K)
    (hr : 0 < R) (hk : 0 ≤ K) (ht : 2*K*|t| ≤ R)
    (hd : D = Complex.I • comm H B) (v : Space N) :
    expval H (turn B t v) ≤ expval H v - t*expval D v + 2*K^2*t^2*‖v‖^2 := by
  let z := (t:ℂ)*Complex.I
  let F := expo B z * H * expo B (-z)
  have hz : ‖z‖ = |t| := by
    unfold z
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have h := w.remainder hr hk (z:=z) (by rwa [hz])
  rw [hz,sq_abs] at h
  have hm : expval (F - (H+z • comm B H)) v ≤ 2*K^2*t^2*‖v‖^2 :=
    (form_bound _ v).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  have h₁ : z • comm B H v = -((t:ℂ) • D v) := by
    have he : comm B H v = -comm H B v := neg_sub _ _ |>.symm
    rw [he,hd,smul_apply,smul_neg,smul_smul]
  have h₂ : expval H (turn B t v) = expval F v := by
    rw [expval,turn_move s]
    rfl
  rw [expval,sub_apply,add_apply,smul_apply,h₁,inner_sub_right,inner_add_right,inner_neg_right,
    inner_smul_right,Complex.sub_re,Complex.add_re,Complex.neg_re,Complex.re_ofReal_mul] at hm
  rw [h₂]
  unfold expval
  linarith only [hm]

theorem drop_bound (he : ∀ i, H (b i) = (E i:ℂ) • b i)
    (h : H.toLinearMap.IsSymmetric) (s : B.toLinearMap.IsSymmetric)
    (hd : D = Complex.I • comm H B) (w : Nested B H R K) (z : Nested D H R L)
    (hr : 0 < R) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (ht : 2*K*|t| ≤ R) (hx : L*|x| ≤ R) (β : ℝ) [Nonempty ι] :
    t*weighted b E D β x - (2*K^2*t^2 + L^2*x^2/2)*mgf H D β x ≤
      drop H E β (rows b B D t x) := by
  have hD : D.toLinearMap.IsSymmetric := hd.symm ▸ hermitian h s
  rw [←tilt_mass he hD,weighted,drop,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [rows,turn_norm s]
  have h₁ := tilt_energy h hD z hr hl hx (he i)
  have h₂ := turn_energy s w hr hk ht hd (tilt D x (b i))
  linarith only [mul_le_mul_of_nonneg_left h₁ (law_pos E β i).le,
    mul_le_mul_of_nonneg_left h₂ (law_pos E β i).le]

end Squeezing.Velocity
