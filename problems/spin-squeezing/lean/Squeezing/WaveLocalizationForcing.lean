module

public import Squeezing.WaveLocalizationExponential

@[expose] public section

/-!
# A weighted comparison principle for finitely many operator paths
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] {F Z : ℝ → ι → E}
variable {W : ι → ℝ} {a b c d t : ℝ}

theorem growth_integral (hb : 0 < b) (t : ℝ) :
    (∫ u in (0:ℝ)..t, Real.exp (b*u)) ≤ Real.exp (b*t)/b := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp hb.ne',integral_exp,mul_zero,
    Real.exp_zero,smul_eq_mul,←div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hb.le

theorem path_bound {f g : ℝ → E} (hb : 0 < b) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (h : ∀ u, HasDerivAt f (g u) u) (hg : Continuous g)
    (hm : ∀ u ∈ Set.Icc 0 t, ‖g u‖ ≤ c*Real.exp (b*u)) :
    ‖f t‖ ≤ ‖f 0‖+c*(Real.exp (b*t)/b) := by
  have hh : ‖f t-f 0‖ ≤ c*(Real.exp (b*t)/b) := by
    rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
      (hg.intervalIntegrable _ _)]
    apply (intervalIntegral.norm_integral_le_integral_norm ht).trans
    have hf : Continuous (fun u => c*Real.exp (b*u)) := by fun_prop
    apply (intervalIntegral.integral_mono_on ht (hg.norm.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) hm).trans
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (growth_integral hb t) hc
  linarith only [hh,norm_sub_norm_le (f t) (f 0)]

/-- A derivative estimate on a weighted uniform ball gives an
exponential comparison uniform over all indices and times. -/
theorem weighted_paths (hW : ∀ i, 0 < W i) (ha : 0 ≤ a) (hb : 0 < b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hsmall : d ≤ b/2)
    (h : ∀ i u, HasDerivAt (fun v => Z v i) (F u i) u)
    (hf : ∀ i, Continuous (fun v => F v i))
    (h0 : ∀ i, ‖Z 0 i‖ ≤ a*W i)
    (hm : ∀ M, 0 ≤ M → ∀ u, 0 ≤ u → (∀ i, ‖Z u i‖ ≤ M*Real.exp (b*u)*W i) →
      ∀ i, ‖F u i‖ ≤ (c+d*M)*Real.exp (b*u)*W i)
    (ht : 0 ≤ t) (i : ι) :
    ‖Z t i‖ ≤ 2*(a+c/b)*Real.exp (b*t)*W i := by
  let f (u : ℝ) (j) := ‖Z u j‖/(Real.exp (b*u)*W j)
  let g (p : Set.Icc (0:ℝ) t × ι) := f p.1 p.2
  have hpos (u : ℝ) (j) := mul_pos (Real.exp_pos (b*u)) (hW j)
  have hc' (j) : Continuous (fun u => f u j) :=
    (continuous_iff_continuousAt.mpr (fun u => (h j u).continuousAt)).norm.div
      (by fun_prop) (fun u => (hpos _ _).ne')
  have hn (p) : 0 ≤ g p := div_nonneg (norm_nonneg _) (hpos _ _).le
  have he (M) (hall : ∀ p, g p ≤ M) (u) (hu : u ∈ Set.Icc 0 t) (j) :
      ‖Z u j‖ ≤ M*Real.exp (b*u)*W j := by
    rw [mul_assoc]
    exact (div_le_iff₀ (hpos _ _)).mp (hall (⟨u,hu⟩,j))
  refine he _ (absorb g hn (finite_bound f hc' t) ?_) t ⟨ht,le_rfl⟩ i
  intro M hM hall p
  let u := (p.1:ℝ)
  let j := p.2
  have hu : u ∈ Set.Icc 0 t := p.1.property
  have hw (v) (hv : v ∈ Set.Icc 0 u) : ‖F v j‖ ≤ (c+d*M)*W j*Real.exp (b*v) := by
    rw [mul_right_comm]
    exact hm M hM v hv.1 (he M hall v ⟨hv.1,hv.2.trans hu.2⟩) j
  have hh := path_bound (f:=fun v => Z v j) hb
    (mul_nonneg (add_nonneg hc (mul_nonneg hd hM)) (hW j).le) hu.1 (h j) (hf j) hw
  have h1 := le_mul_of_one_le_right (mul_nonneg ha (hW j).le)
    (Real.one_le_exp_iff.mpr (mul_nonneg hb.le hu.1))
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mpr (by linarith only [hsmall]) :
      d/b ≤ 1/2) hM) (hpos u j).le
  apply (div_le_iff₀ (hpos u j)).mpr
  apply hh.trans
  rw [div_eq_mul_inv] at h2
  simp only [div_eq_mul_inv]
  linarith only [h0 j,h1,h2]

end Squeezing.WaveLocalization
