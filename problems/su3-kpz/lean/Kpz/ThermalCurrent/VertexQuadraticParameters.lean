import Kpz.ThermalCurrent.VertexQuadraticProfile

/-!
# Uniform bounds on every positive scalar derivative
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped ContDiff

namespace Kpz.ThermalCurrent.Quadratic.Scaling

variable {s : ℕ} {h u : ℝ}

def params (s : ℕ) (u : ℝ) : Params := ((s:ℝ)⁻¹,(s:ℝ)/u)

lemma parameters (hs : 1 ≤ s) (hu : (s:ℝ) ≤ u) : params s u ∈ square := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hu' := lt_of_lt_of_le (zero_lt_one.trans_le hs') hu
  exact ⟨⟨by change 0 ≤ (s:ℝ)⁻¹; positivity,inv_le_one_of_one_le₀ hs'⟩,
    ⟨by change 0 ≤ (s:ℝ)/u; positivity,(div_le_one hu').mpr hu⟩⟩

lemma ratio_sq (hs : 1 ≤ s) (hu : 0 < u) (h z : ℝ) :
    (r s h (u-z)/u^2)^2 = radical h (params s u) (u⁻¹*z) := by
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hs
  rw [div_pow,r_sq]
  simp only [radical,main,tail,c,width,params]
  field_simp
  ring

lemma ratio (hh : 0 < h) (hs : 1 ≤ s) (hu : 0 < u) (z : ℝ) :
    root h (params s u) (u⁻¹*z) = r s h (u-z)/u^2 := by
  rw [root,← ratio_sq hs hu,Real.sqrt_sq (div_nonneg (r_pos s hh _).le (sq_nonneg _))]

lemma positive (hh : 0 < h) (hs : 1 ≤ s) (hu : 0 < u) (z : ℝ) :
    0 < radical h (params s u) z := by
  have he := ratio_sq hs hu h (u*z)
  rw [inv_mul_cancel_left₀ hu.ne'] at he
  rw [← he]
  exact sq_pos_of_pos (div_pos (r_pos s hh _) (sq_pos_of_pos hu))

def coeff (f : Params → ℝ → ℝ) (s : ℕ) (u z : ℝ) :=
  ((s:ℝ)/u) * f (params s u) (u⁻¹*z)

structure JetEstimate (m : ℕ) (f : ℝ → ℝ) (a : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ n ≤ m, ‖iteratedDeriv (n+1) f 0‖ ≤ a

lemma family {f : Params → ℝ → ℝ} (hh : 0 < h)
    (hf : ∀ p z, 0 < radical h p z → ContDiffAt ℝ ∞ (Function.uncurry f) (p,z))
    (m : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ {s : ℕ} {u : ℝ}, 1 ≤ s → (s:ℝ) ≤ u →
      JetEstimate m (coeff f s u) (A*((s:ℝ)/u)^2 / s) := by
  obtain ⟨A,hA,hc⟩ := uniform_derivatives (fun p _ => hf p 0 (at_zero h p)) (m+1)
  refine ⟨A,hA,?_⟩
  intro s u hs hu
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hu' := lt_of_lt_of_le (zero_lt_one.trans_le hs') hu
  have hd : ContDiff ℝ ∞ (f (params s u)) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact ContDiffAt.comp z (f:=fun t => (params s u,t))
      (g:=Function.uncurry f) (hf _ z (positive hh hs hu' z)) (by fun_prop)
  refine ⟨?_,fun n hn => ?_⟩
  · exact contDiff_const.mul (hd.comp (contDiff_const.mul contDiff_id))
  have ht := hc _ (parameters hs hu) (n+1) (Nat.add_le_add_right hn 1)
  have hj : u⁻¹^(n+1) ≤ u⁻¹ := by
    have hm := pow_le_one₀ (inv_nonneg.mpr hu'.le)
      (inv_le_one_of_one_le₀ (hs'.trans hu)) (n:=n)
    rw [pow_succ]
    exact mul_le_of_le_one_left (by positivity) hm
  unfold coeff
  simp only [iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_smul (contDiff_infty.mp hd (n+1)),mul_zero]
  rw [norm_mul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ (s:ℝ)/u by positivity),
    abs_of_nonneg (show 0 ≤ u⁻¹^(n+1) by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hj ht (norm_nonneg _) (by positivity))
    (by positivity)).trans_eq (by
      have hs₀ := zero_lt_one.trans_le hs'
      field_simp)

end Kpz.ThermalCurrent.Quadratic.Scaling
