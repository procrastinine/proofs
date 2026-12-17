import Kpz.ThermalState.RealWindow
import Kpz.ThermalState.Sensitivity

/-!
# Static comparison for an interior observable

We bound the error of a Gibbs mean by the operator norm times
a single boundary cost, uniformly over the interior algebra.
This also controls connected products and a second observable
approximated in norm, such as a truncated time evolution.
-/

noncomputable section

open Matrix Finset Kpz.Singlet Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalState

variable {d n m o w r : ℕ} [NeZero d] {η : Bond d} {t K β M : ℝ}

def bulkConnected (η : Bond d) (β : ℝ) (X Y : Obs d (m+1)) : ℂ :=
  bulkValue η β (X*Y) - bulkValue η β X * bulkValue η β Y

theorem bulk_norm (η : Bond d) (β : ℝ) (A : Obs d (m+1)) :
    ‖bulkValue η β A‖ ≤ ‖A‖ := by
  apply le_of_tendsto (window_tendsto η β A).norm
  refine Filter.Eventually.of_forall fun i => ?_
  rw [openWindow,HZ_all]
  exact (norm_gibbs_le _ _ _ (bondEnergy_herm _ _)).trans
    (Kpz.Experiment.norm_padL_le (by omega) _ _)

/-- The offset and the number of bonds of a subinterval are
specified in the ambient open or periodic interval. -/
def WindowError (η : Bond d) (β : ℝ) (H : Obs d (n+1)) (o m : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Obs d (m+1),
    ‖gibbs H β (padL d 0 (n+1) o (m+1) A) - bulkValue η β A‖ ≤ ε * ‖A‖

namespace WindowError

theorem chain (B : Buffer M) (hβ : correctionBound η β ≤ M)
    (hl : 3*r+2 ≤ o) (hr : o+m+(3*r+1) ≤ n) :
    WindowError η β (bondEnergy η (univ : Finset (Fin n))) o m
      (2*B.change * (B.q⁻¹)^r) := by
  intro A
  have h := window_error η β A B hβ hl (show 3*r+1 ≤ n-(o+m) by omega)
  rw [window_eq _ _ _ (show o+m+(n-(o+m))=n by omega),HZ_all] at h
  rw [inv_pow,mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (pow_pos B.qpos _)]
  exact h

variable {H : Obs d (n+1)} {ε : ℝ}

theorem pair (h : WindowError η β H o m ε) (hH : Hᴴ = H)
    (ho : o+(m+1) ≤ n+1) (he : 0 ≤ ε) (X Y : Obs d (m+1)) :
    ‖connected H β (padL d 0 (n+1) o (m+1) X) (padL d 0 (n+1) o (m+1) Y) -
      bulkConnected η β X Y‖ ≤ 3*ε*‖X‖*‖Y‖ := by
  let F := fun A => gibbs H β (padL d 0 (n+1) o (m+1) A)
  let G := fun A : Obs d (m+1) => bulkValue η β A
  have hxy : ‖F (X*Y) - G (X*Y)‖ ≤ ε * (‖X‖ * ‖Y‖) :=
    (h _).trans (mul_le_mul_of_nonneg_left (norm_mul_le ..) he)
  have hy : ‖F Y‖ ≤ ‖Y‖ :=
    (norm_gibbs_le _ _ _ hH).trans (Kpz.Experiment.norm_padL_le ho _ _)
  rw [connected,bulkConnected,← padL_mul ho]
  change ‖F (X*Y) - F X * F Y - (G (X*Y) - G X * G Y)‖ ≤ _
  rw [show F (X*Y) - F X * F Y - (G (X*Y) - G X * G Y) =
    (F (X*Y) - G (X*Y)) - (F X - G X) * F Y - G X * (F Y - G Y) by ring]
  have h₁ : ‖(F X-G X)*F Y‖ ≤ ε * ‖X‖ * ‖Y‖ :=
    (norm_mul_le ..).trans (mul_le_mul (h X) hy (norm_nonneg _) (by positivity))
  have h₂ : ‖G X*(F Y-G Y)‖ ≤ ‖X‖ * (ε * ‖Y‖) :=
    (norm_mul_le ..).trans (mul_le_mul (bulk_norm η β X) (h Y)
      (norm_nonneg _) (norm_nonneg _))
  refine (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans
    (add_le_add hxy h₁)) h₂).trans_eq ?_)
  ring

theorem measurement (h : WindowError η β H o m ε) (hH : Hᴴ = H)
    (ho : o+(m+1) ≤ n+1) (he : 0 ≤ ε) (X Y : Obs d (m+1))
    (Z : Obs d (n+1)) {δ : ℝ} (hz : ‖Z - padL d 0 (n+1) o (m+1) Y‖ ≤ δ) :
    ‖connected H β (padL d 0 (n+1) o (m+1) X) Z -
      bulkConnected η β X Y‖ ≤ 2*‖X‖*δ + 3*ε*‖X‖*‖Y‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (connected H β (padL d 0 (n+1) o (m+1) X) (padL d 0 (n+1) o (m+1) Y)) _).trans
      (add_le_add ?_ (h.pair hH ho he X Y))
  rw [← connected_sub_second]
  exact (norm_connected _ _ hH _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (Kpz.Experiment.norm_padL_le ho _ _) (by norm_num))
    hz (norm_nonneg _) (by positivity))

end WindowError
end Kpz.ThermalState
