import Kpz.Profile.WaveSmearMoment

/-!
# Smeared autocorrelations at the fusion point

The off-diagonal estimate needs only interior shifts. Its integrated
consequence extends to the closed strip because every coefficient
of a word depends continuously on the gate at fusion.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut.Smear

open Real Set

variable {a b B η : ℝ}

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {i : RowIndex d} {M ρ t y : ℝ} {f : ℝ → ℂ}

def Separated (q : Matrix (Fin d) (Fin d) ℂ) (i : RowIndex d) (t B η : ℝ)
    (ht : t ∈ Ico (0:ℝ) 1) : Prop :=
  ∀ (y : ℝ) (hy : y ∈ Ico (0:ℝ) 1), t ≤ y → ∀ u v : ℝ, η^2 ≤ |u-v| → |u-v| ≤ 1 →
    ‖⟪cutDifference q i u t y (interior_parameter ht).le (interior_parameter hy).le,
      cutDifference q i v t y (interior_parameter ht).le (interior_parameter hy).le⟫_ℂ‖ ≤ B^2 * η^2

lemma Separated.interior {ht : t ∈ Ico (0:ℝ) 1} (hg : Separated q i t B η ht)
    (hB : 0 ≤ B) (hη : 0 < η) (hr : Rate q i M B ρ) (hw : Window a b M f)
    (hy : y ∈ Ico (0:ℝ) 1) (hty : t ≤ y) :
    ‖∫ u in Icc a b, f u • cutDifference q i u t y
      (interior_parameter ht).le (interior_parameter hy).le‖ ≤ 3*B*η := by
  refine norm_integral hw.width hB hη.le (hr.weighted_integrable hw _ _)
    (fun _ hu => hr.weighted_size hw _ _ hu) ?_
  intro u hu v hv huv
  rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,Complex.norm_conj]
  refine (mul_le_of_le_one_left (by positivity) (hw.size u hu)).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (hw.size v hv)).trans ?_
  exact hg y hy hty u v huv (hw.distance hu hv)

theorem Separated.endpoint {ht : t ∈ Ico (0:ℝ) 1} (hg : Separated q i t B η ht)
    (hB : 0 ≤ B) (hη : 0 < η) (hr : Rate q i M B ρ) (hw : Window a b M f) :
    ‖∫ u in Icc a b, f u • cutDifference q i u t 1
      (interior_parameter ht).le (by simp)‖ ≤ 3*B*η := by
  have hy (n : ℕ) := (grid_bounds ht n).2
  have hl (u : ℝ) (w : Word d) :=
    pairedCut_word_limit q i u (fun n => unit_coe (hy n)) (grid_limit t) w
  let F (n : ℕ) (u : ℝ) := f u • cutDifference q i u t (grid t n)
    (interior_parameter ht).le (interior_parameter (hy n)).le
  refine endpoint_bound (F := F) (fun _ => hr.weighted_integrable hw _ _)
    (hr.weighted_integrable hw _ _) ?_ (fun _ _ hu => hr.weighted_size hw _ _ hu)
    (fun n => hg.interior hB hη hr hw (hy n) (grid_bounds ht n).1)
  intro u w
  simp only [F,cutDifference,lp.coeFn_smul,lp.coeFn_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (hl u w))

theorem Separated.moment {ht : t ∈ Ico (0:ℝ) 1} (hg : Separated q i t B η ht)
    (hB : 0 ≤ B) (hη : 0 < η) (hρ : 0 < ρ) (hr : Rate q i M B ρ) (hw : Window a b M f)
    (l : ℕ) :
    let z := ∫ u in Icc a b, f u • cutDifference q i u t 1 (interior_parameter ht).le (by simp)
    ‖⟪z,averaged z l⟫_ℂ‖ ≤ 6*B^2*η / (1+ρ)^l :=
  hr.weighted_moment hw hB hρ _ _ (hg.endpoint hB hη hr hw) l

end Kpz.Profile.Cut.Smear
