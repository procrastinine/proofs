module

public import Kpz.Profile.WaveSquarePower

/-!
# A radius balancing two unequal durations

Only the signed difference of the imaginary clocks has to be small.
The interval from the required minimum radius to a linear upper bound
always contains a suitable point, including when the shorter edge has
zero length.
-/

@[expose] public section

noncomputable section

open Set Real

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {L l u R : ℝ}

theorem balanced_radius (hL : 10^27 ≤ L) (hl₀ : 0 ≤ l) (hl₁ : l ≤ L)
    (hu₀ : 0 ≤ u) (hu : u ≤ l) :
    ∃ R : ℝ, exp (1/(100*L)) ≤ R ∧ R ≤ 100*L ∧ |u*R^2-l/R^2| ≤ 0.41 := by
  have hp : 0 < L := by linarith only [hL]
  let r := exp (1/(100*L))
  have hr : 1 ≤ r := one_le_exp (by positivity)
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hm : |2*(1/(100*L))| ≤ 0.001 := by
    rw [abs_of_pos (by positivity)]
    field_simp
    linarith only [hL]
  obtain ⟨hd,hs⟩ := exp_difference hm
  rw [two_mul,Real.exp_neg,Real.exp_add,← sq] at hd hs
  change (r^2)⁻¹ + r^2 ≤ 2.01 at hs
  rw [← inv_pow] at hs
  have hmax : r ≤ 100*L := by
    nlinarith only [hs,sq_nonneg r⁻¹,hr,hL]
  let f := fun x : ℝ => u*x^2-l/x^2
  have hleft : f r ≤ 0.41 := by
    rw [← two_mul,abs_of_pos (by positivity : 0 < 2*(1/(100*L)))] at hd
    change |(r^2)⁻¹-r^2| ≤ _ at hd
    have he : r^2 - (r^2)⁻¹ ≤ 2.002 * (2*(1/(100*L))) := by
      linarith only [(abs_le.mp hd).1]
    have ht := mul_le_mul_of_nonneg_left he hl₀
    have hu' := mul_le_mul_of_nonneg_right hu (sq_nonneg r)
    have hv : l * (2.002 * (2*(1/(100*L)))) ≤ 0.41 := by
      field_simp
      linarith only [hl₁,hL]
    unfold f
    rw [div_eq_mul_inv]
    linarith only [ht,hu',hv]
  by_cases hroom : -0.41 ≤ f r
  · exact ⟨r,le_rfl,hmax,abs_le.mpr ⟨hroom,hleft⟩⟩
  have hright : -0.41 ≤ f (100*L) := by
    have hh : l/(100*L)^2 ≤ 0.41 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hl₁,hL,hp]
    unfold f
    linarith only [hh,mul_nonneg hu₀ (sq_nonneg (100*L))]
  have hc : ContinuousOn f (Icc r (100*L)) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).sub
      (continuousOn_const.div (continuousOn_id.pow 2)
        (fun _ hx => (pow_pos (hr'.trans_le hx.1) 2).ne'))
  obtain ⟨R,hR,hv⟩ := intermediate_value_Icc hmax hc
    (show (-0.41:ℝ) ∈ Icc (f r) (f (100*L)) from ⟨le_of_not_ge hroom,hright⟩)
  refine ⟨R,hR.1,hR.2,?_⟩
  change |f R| ≤ _
  rw [hv]
  norm_num

lemma balanced_imaginary (hL : 10^27 ≤ L) (hl₀ : 0 ≤ l) (hl₁ : l ≤ L)
    (hR : 1 ≤ R) (hd : |u*R^2-l/R^2| ≤ 0.41) {a : ℂ} (ha : ‖a‖ = R) :
    u*a.im^2 ≤ 2*L ∧ l*a⁻¹.im^2 ≤ 2*L ∧ |u*a.im^2-l*a⁻¹.im^2| ≤ 0.41 := by
  have hp : 0 < R := by linarith only [hR]
  have ht : a.im^2/R^2 ≤ 1 := by
    rw [div_le_one (by positivity),← sq_abs a.im]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm a).trans_eq ha) _
  have he : u*a.im^2-l*a⁻¹.im^2 = (u*R^2-l/R^2)*(a.im^2/R^2) := by
    rw [Complex.inv_im,← Complex.sq_norm,ha]
    field_simp
  have hv : |u*a.im^2-l*a⁻¹.im^2| ≤ 0.41 := by
    rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ a.im^2/R^2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans hd
  have hg : l*a⁻¹.im^2 ≤ L := by
    have hh : |a⁻¹.im| ≤ 1 := (Complex.abs_im_le_norm _).trans (by
      rw [norm_inv,ha]
      exact inv_le_one_of_one_le₀ hR)
    have hh' : a⁻¹.im^2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) hh
    exact (mul_le_of_le_one_right hl₀ hh').trans hl₁
  exact ⟨by linarith only [hg,(abs_le.mp hv).2,hL],by linarith only [hg,hL],hv⟩

lemma balanced_cap (hL : 0 < L) {m : ℕ} {A : ℝ} (hm : (m:ℝ) ≤ 34*L)
    (ha : A ≤ 0.41) :
    1.6*10^6*exp A*(m:ℝ)^(3/2:ℝ) + 1.6*10^6*exp A*(m:ℝ)^(3/2:ℝ) ≤ cap L := by
  have he : exp A ≤ 1.55 := by
    apply le_trans (exp_le_exp.mpr ha)
    rw [show (0.41:ℝ) = ↑(8:ℕ)*(0.41/8) by norm_num, exp_nat_mul]
    have hx := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 0.41/8)
      (by norm_num)
    exact (pow_le_pow_left₀ (exp_pos _).le hx 8).trans (by norm_num)
  rw [← two_mul,← mul_assoc,← mul_assoc]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2*(1.6*10^6)))
    (Real.rpow_le_rpow (by positivity) hm (by norm_num : (0:ℝ) ≤ 3/2)) (by positivity)
    (by positivity))
  apply (sq_le_sq₀ (by positivity) (cap_pos hL).le).mp
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),cap_sq hL,
    show (3/2:ℝ)*(↑(2:ℕ):ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  ring_nf
  gcongr
  norm_num

end Kpz.Profile.UniformColour.Certificate.Square
