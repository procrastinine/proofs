import Kpz.Profile.WaveCutIntegral

/-!
# Smearing a Gram kernel with a narrow diagonal

On an interval of length at most one, the set of pairs of rapidities
within a distance η² of one another has area at most 2η². Uniform
bounds on the vectors suffice there. Away from this set a bound
of order η² on their inner products gives the same order for the
squared norm of the integral.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut.Smear

open Real Set

variable {a b B η : ℝ}

lemma integral_bound {f : ℝ → ℂ} (hw : b - a ≤ 1) (hb : 0 ≤ B)
    (h : ∀ x ∈ Icc a b, ‖f x‖ ≤ B) : ‖∫ x in Icc a b, f x‖ ≤ B := by
  refine (norm_integral_le_of_norm_le (integrable_const B)
    ((ae_restrict_mem measurableSet_Icc).mono h)).trans ?_
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,volume_real_Icc]
  exact mul_le_of_le_one_left hb (max_le hw zero_le_one)

lemma kernel_bound {f : ℝ → ℂ} (hw : b - a ≤ 1) (u : ℝ)
    (h : ∀ x ∈ Icc a b, ‖f x‖ ≤ 4*B^2)
    (hg : ∀ x ∈ Icc a b, η^2 ≤ |u-x| → ‖f x‖ ≤ B^2 * η^2) :
    ‖∫ x in Icc a b, f x‖ ≤ 9 * B^2 * η^2 := by
  let I := Icc a b
  let J := Icc (u-η^2) (u+η^2)
  let μ := volume.restrict I
  have hJ : MeasurableSet J := measurableSet_Icc
  have hμ : μ.real J ≤ 2 * η^2 := by
    rw [measureReal_restrict_apply hJ]
    refine (measureReal_mono inter_subset_left (by unfold J; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).trans ?_
    rw [volume_real_Icc]
    exact max_le (by linarith) (by positivity)
  have hμ' : μ.real univ ≤ 1 := by
    rw [measureReal_restrict_apply_univ,volume_real_Icc]
    exact max_le hw zero_le_one
  have hc := (integrable_const (μ := μ) (4 * B^2)).indicator hJ
  have hd := integrable_const (μ := μ) (B^2 * η^2)
  refine (norm_integral_le_of_norm_le (hc.add hd) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (s := I) measurableSet_Icc] with x hx
    by_cases hx' : x ∈ J
    · rw [Pi.add_apply,indicator_of_mem hx']
      exact (h x hx).trans (le_add_of_nonneg_right (by positivity))
    rw [Pi.add_apply,indicator_of_notMem hx',zero_add]
    apply hg x hx
    by_contra! he
    apply hx'
    rw [abs_lt] at he
    exact ⟨by linarith [he.2],by linarith [he.1]⟩
  · simp only [Pi.add_apply]
    rw [integral_add hc hd,integral_indicator_const _ hJ,integral_const,
      smul_eq_mul,smul_eq_mul]
    calc
      _ ≤ (2*η^2)*(4*B^2) + 1*(B^2*η^2) := by gcongr
      _ = _ := by ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem norm_integral (hw : b - a ≤ 1) (hB : 0 ≤ B) (hη : 0 ≤ η)
    {f : ℝ → H} (hi : IntegrableOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, ‖f x‖ ≤ 2*B)
    (hg : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, η^2 ≤ |x-y| →
      ‖⟪f x,f y⟫_ℂ‖ ≤ B^2 * η^2) :
    ‖∫ x in Icc a b, f x‖ ≤ 3 * B * η := by
  let z := ∫ x in Icc a b, f x
  have hp : ‖⟪z,z⟫_ℂ‖ ≤ 9 * B^2 * η^2 := by
    conv_lhs => arg 1; arg 2; unfold z
    rw [← integral_inner hi]
    refine integral_bound hw (by positivity) ?_
    intro x hx
    rw [← inner_conj_symm,Complex.norm_conj]
    rw [← integral_inner hi]
    refine kernel_bound hw x ?_ (hg x hx)
    intro y hy
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul (h x hx) (h y hy) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg z)] at hp
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 3*B*η)).mp
    (hp.trans_eq (by ring))

end Kpz.Profile.Cut.Smear
