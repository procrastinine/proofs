module

public import Squeezing.PairFrequencyOneFieldLimit

@[expose] public section

/-!
# The leading nonlinear term

The derivative of each summand is negative. Consequently the
coefficient of the cubic phase correction is strictly positive
when the grid density and coupling are nonzero. A uniform quadratic
error bound in the squared field holds at every nonnegative field.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency.One
open Filter MeasureTheory Set
open scoped Topology

variable {N t γ W r g y : ℝ} {d : ℕ}

/-- The coefficient Lγ from the derivative at zero squared field. -/
def curvature (γ W r g : ℝ) := -limit F₁ γ W r g 0

theorem curvature_formula (γ W r g : ℝ) :
    curvature γ W r g = -(scale γ W r g * γ) * ∫ v in Ioi (0:ℝ), v^γ*F₁ (v^2) := by
  simp only [curvature,limit,fieldIntegral,add_zero,neg_mul]

theorem negative_integral (hγ : 0 < γ) (hu : γ < 2) : γ*fieldIntegral F₁ γ 0 < 0 := by
  let f := integrand F₁ γ 0
  have hi : IntegrableOn f (Ioi 0) := integrable
    (F₁_control.shape_envelope hγ (by norm_num; linarith) le_rfl)
  have hp (x : ℝ) (hx : 0 < x) : 0 < -f x := by
    have hv := Real.rpow_pos_of_pos hx (1/γ)
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hv (F₁_neg (by positivity)))
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun x => -f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (hp x hx).le
  have hh : 0 < ∫ x in Ioi (0:ℝ), -f x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi.neg).mpr
    have he : Ioi (0:ℝ) ⊆ Function.support (fun x => -f x) ∩ Ioi 0 :=
      fun _ hx => ⟨(hp _ hx).ne',hx⟩
    exact (isOpen_Ioi.measure_pos volume ⟨1,zero_lt_one⟩).trans_le (measure_mono he)
  rw [integral_neg,neg_pos] at hh
  rw [←integral_shape F₁ hγ]
  exact hh

theorem curvature_pos (hγ : 0 < γ) (hu : γ < 2) (hW : 0 < W) (hr : 0 < r) (hg : g ≠ 0) :
    0 < curvature γ W r g := by
  rw [curvature,limit,mul_assoc]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (by unfold scale; positivity) (negative_integral hγ hu))

theorem curvature_limit {Ns ts : ℕ → ℝ} {ds : ℕ → ℕ}
    (hγ : 0 < γ) (hu : γ < 2) (hW : 0 < W) (hr : 0 < r) (g : ℝ)
    (hN : Tendsto Ns atTop atTop) (ht : Tendsto ts atTop atTop)
    (hd : Tendsto (fun n => (ds n:ℝ)/Ns n) atTop (𝓝 r))
    (hm : Tendsto (fun n => (ts n)^γ/Ns n) atTop (𝓝 0)) :
    Tendsto (fun n => -(U₁ (Ns n) (ds n) γ W g (ts n) 0 / (ts n)^(1-γ))) atTop
      (𝓝 (curvature γ W r g)) :=
  ((derivatives_uniform hγ hu hW hr g hN ht hd hm).1.tendsto_at
    (show (0:ℝ) ∈ Ici 0 from le_rfl)).neg

private theorem twice {f f' f'' : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hy : 0 ≤ y)
    (hd : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x)
    (he : ∀ x, 0 ≤ x → HasDerivAt f' (f'' x) x) (hb : ∀ x, 0 ≤ x → |f'' x| ≤ K) :
    |f y - f 0 - f' 0*y| ≤ K*y^2 := by
  have hs (x : ℝ) (hx : x ∈ Icc 0 y) : ‖f' x-f' 0‖ ≤ K*y := by
    apply ((convex_Icc (0:ℝ) y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Icc 0 y) (f := f') (f' := f'') (C := K) (fun s hs => (he s hs.1).hasDerivWithinAt)
      (fun s hs => by rw [Real.norm_eq_abs]; exact hb s hs.1) (left_mem_Icc.mpr hy) hx).trans
    rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact mul_le_mul_of_nonneg_left hx.2 hK
  have ht (x : ℝ) (hx : x ∈ Icc 0 y) :
      HasDerivAt (fun s => f s-f 0-f' 0*s) (f' x-f' 0) x := by
    simpa only [mul_one] using! ((hd x hx.1).sub_const (f 0)).sub
      ((hasDerivAt_id' x).const_mul (f' 0))
  have hh := (convex_Icc (0:ℝ) y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => f s-f 0-f' 0*s) (f' := fun s => f' s-f' 0) (C := K*y)
    (fun x hx => (ht x hx).hasDerivWithinAt) hs (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy)
  simpa only [sub_self,mul_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hy,mul_assoc,sq] using hh

def size (γ W r g : ℝ) := |scale γ W r g| * |envelopeArea 1 γ|

theorem size_nonneg (γ W r g : ℝ) : 0 ≤ size γ W r g := by unfold size; positivity

theorem U_bounds (hN : 0 < N) (hd : 0 < d) (hγ : 0 < γ) (hu : γ < 2)
    (hW : 0 < W) (g : ℝ) (ht : 0 < t) (hy : 0 ≤ y) :
    |U₁ N d γ W g t y| ≤ size γ W (d/N) g * t^(1-γ) ∧
    |U₂ N d γ W g t y| ≤ size γ W (d/N) g * t^(1-γ) := by
  have hsize : |scale γ W (d/N) g| * envelopeArea 1 γ * t^(1-γ) ≤
      size γ W (d/N) g * t^(1-γ) := by
    unfold size
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _))
      (by positivity)
  exact ⟨(field_bound F₁_control hN hd hγ (by norm_num; linarith) hW g ht hy).trans hsize,
    (field_bound F₂_control hN hd hγ (by norm_num; linarith) hW g ht hy).trans hsize⟩

theorem taylor (hN : 0 < N) (hd : 0 < d) (hγ : 0 < γ) (hu : γ < 2)
    (hW : 0 < W) (g : ℝ) (ht : 0 < t) (hy : 0 ≤ y) :
    |U N d γ W g t y - mu N d γ W g t - U₁ N d γ W g t 0*y| ≤
      size γ W (d/N) g * t^(1-γ) * y^2 := by
  rw [←U_zero N d γ hW g ht]
  apply twice (f'' := U₂ N d γ W g t) (mul_nonneg (size_nonneg _ _ _ _) (by positivity)) hy
    (fun _ => U_deriv N d γ hW g ht) (fun _ => U₁_deriv N d γ hW g ht)
  exact fun _ hy' => (U_bounds hN hd hγ hu hW g ht hy').2

end Squeezing.PairNoise.Frequency.One
