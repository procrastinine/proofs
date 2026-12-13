import Kpz.Profile.WaveSquarePhysicalWard
import Kpz.Profile.WaveSquareRectangleWindow
import Kpz.Profile.WaveSquareTimeIncrement

/-!
# Time evolution of the finite-colour expectation

Joining a horizontal and a vertical rectangle gives the derivative
of the mean sign operator. The rotation identities then identify the
drift as the Schur flow averaged over the samples, with an explicit
colour correction.
-/

noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Schur Square.Disk Square.Circle

variable (n : ℕ) [NeZero n] {K₀ Z : Op Space} {t : ℝ}

def sumDrift (K₀ : Op Space) (t : ℝ) :=
  (2:ℂ) • (meanDrift n K₀ (fun _ => t) false + meanDrift n K₀ (fun _ => t) true)

variable (hk : ∀ j : ℤ, K₀ (basis j) = if 0 ≤ j then basis j else -(basis j))
  (hz : ∀ j : ℤ, Z (basis j) = basis (j+1))

include hk

theorem mean_time (ht : 0 ≤ t) :
    deterministic K₀ (regular n) t =
      (2:ℂ) • meanProjection n K₀ (fun _ => t) - 1 := by
  have h := square n ht
  have hp := (projection_moments n (fun _ => ht) K₀).integrable
  rw [deterministic,regular_of_nonneg n ht,← Kernels.to_operator]
  refine (rotor_mean (h.local_bound fun _ => ht) h.factored hk).symm.trans ?_
  change (∫ A, (2:ℂ) • traceProjection K₀ A - 1 ∂timed n (fun _ => t)) = _
  have hs : Integrable (fun A => (2:ℂ) • traceProjection K₀ A) (timed n (fun _ => t)) := hp.smul (2:ℂ)
  rw [integral_sub hs (integrable_const _),integral_smul,integral_const]
  simp [meanProjection]

theorem time_increment (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) R, ∀ r ∈ Ioc (0:ℝ) 1,
      Time.Increment (deterministic K₀ (regular n) t) (deterministic K₀ (regular n) (t+r^2))
        (sumDrift n K₀ t) (sumDrift n K₀ (t+r^2)) r C := by
  obtain ⟨A,ha,hA⟩ := rectangle_window n hk R false
  obtain ⟨B,hb,hB⟩ := rectangle_window n hk (R+1) true
  refine ⟨10*(A+B),by positivity,fun t ht r hr => ?_⟩
  let T := fun _ : Bool => t
  let U := advance T false r
  have h₀ : ∀ e, 0 ≤ T e := fun _ => ht.1
  have h₁ : ∀ e, T e ≤ R := fun _ => ht.2
  have he : advance U true r = (fun _ => t+r^2) := by
    funext b
    cases b <;> rfl
  have h₃ := hB U (advance_nonneg h₀ false r) (advance_upper h₁ false hr) r hr
  unfold Taylor at h₃
  rw [he] at h₃
  rw [mean_time n hk ht.1,mean_time n hk (add_nonneg ht.1 (sq_nonneg r))]
  exact Time.combine (x:=meanProjection n K₀ T) (y:=meanProjection n K₀ U)
    (z:=meanProjection n K₀ (fun _ => t+r^2)) (u:=meanDrift n K₀ T)
    (v:=meanDrift n K₀ U) (w:=meanDrift n K₀ (fun _ => t+r^2))
    hr.1.le ha hb (hA T h₀ h₁ r hr) h₃ 1

lemma variation_window (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) R, ∀ r ∈ Ioc (0:ℝ) 1,
      let Δ := ideal.op (Kernels.lift (regular n (t+r^2))-Kernels.lift (regular n t))
      ‖Δ‖ ≤ C*r ∧ ‖Δ-r^2 • sumDrift n K₀ t‖ ≤ C*r^3 := by
  obtain ⟨C,hC,h⟩ := time_increment n hk R
  refine ⟨C,hC,fun t ht r hr => ?_⟩
  have hg := h t ht r hr
  dsimp only
  rw [map_sub]
  simpa only [deterministic,add_sub_add_left_eq_sub] using! And.intro hg.control hg.initial

theorem time_derivative (ht : 0 ≤ t) :
    HasDerivWithinAt (deterministic K₀ (regular n)) (sumDrift n K₀ t) (Ici 0) t := by
  obtain ⟨C,_,h⟩ := time_increment n hk t
  exact Time.of_increments (D:=sumDrift n K₀) ht h

include hz

theorem drift_formula (ht : 0 ≤ t) :
    sumDrift n K₀ t =
      (∫ A, flow Z (deterministic K₀ (regular n) t + ideal.op (fluctuation n t A))
        ∂distributionAt n t) + Square.correction (deterministic K₀ (regular n) t) Z n := by
  have hi (e : Bool) := (drift_moments n (fun _ => ht) K₀ e).integrable
  rw [← averaged_drift n hk ht 1 1 Z,sumDrift,meanDrift,meanDrift,← integral_add (hi false) (hi true),
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards with A
  rw [traceDrift,traceDrift,multiplierAt_first hz,multiplierAt_second hz]
  rfl

theorem physical_derivative (ht : 0 ≤ t) :
    StrongDeriv (deterministic K₀ (regular n))
      ((∫ A, flow Z (deterministic K₀ (regular n) t + ideal.op (fluctuation n t A))
        ∂distributionAt n t) + Square.correction (deterministic K₀ (regular n) t) Z n) t := by
  rw [← drift_formula n hk hz ht]
  intro v
  exact ((ContinuousLinearMap.apply ℂ Space v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt
    t (time_derivative n hk ht)

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
