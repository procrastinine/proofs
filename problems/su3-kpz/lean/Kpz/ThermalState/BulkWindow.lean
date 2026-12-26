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

variable {f : Kpz.Yangian.One d}

def fieldConnected (η : Bond d) (β : ℝ) (f : Kpz.Yangian.One d) (X Y : Obs d (m+1)) : ℂ :=
  fieldValue η β f (X*Y) - fieldValue η β f X * fieldValue η β f Y

theorem field_norm (η : Bond d) (β : ℝ) (A : Obs d (m+1)) (hf : η.Conserves f) (hf' : fᴴ = f) :
    ‖fieldValue η β f A‖ ≤ ‖A‖ := by
  apply le_of_tendsto (fieldWindow_tendsto η β A hf hf').norm
  refine Filter.Eventually.of_forall fun i => ?_
  rw [fieldWindow]
  exact (norm_gibbs_le _ _ _ (fieldEnergy_herm _ _ hf' _)).trans
    (Kpz.Experiment.norm_padL_le (by omega) _ _)

/-- The offset and the number of bonds of a subinterval are
specified in the ambient open or periodic interval. -/
def FieldWindowError (η : Bond d) (β : ℝ) (f : Kpz.Yangian.One d) (H : Obs d (n+1)) (o m : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Obs d (m+1),
    ‖gibbs H 1 (padL d 0 (n+1) o (m+1) A) - fieldValue η β f A‖ ≤ ε * ‖A‖

namespace FieldWindowError

variable (hf : η.Conserves f) (hf' : fᴴ = f)
include hf hf'

theorem chain (B : Buffer M) (hβ : correctionBound η β ≤ M)
    (hl : 3*r+2 ≤ o) (hr : o+m+(3*r+1) ≤ n) :
    FieldWindowError η β f (fieldEnergy η β f n) o m
      (2*B.change * (B.q⁻¹)^r) := by
  intro A
  have h := fieldWindow_error η β A hf hf' B hβ hl (show 3*r+1 ≤ n-(o+m) by omega)
  rw [fieldWindow_eq _ _ _ _ (show o+m+(n-(o+m))=n by omega)] at h
  rw [inv_pow,mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (pow_pos B.qpos _)]
  exact h

variable {H : Obs d (n+1)} {ε : ℝ}

theorem pair (h : FieldWindowError η β f H o m ε) (hH : Hᴴ = H)
    (ho : o+(m+1) ≤ n+1) (he : 0 ≤ ε) (X Y : Obs d (m+1)) :
    ‖connected H 1 (padL d 0 (n+1) o (m+1) X) (padL d 0 (n+1) o (m+1) Y) -
      fieldConnected η β f X Y‖ ≤ 3*ε*‖X‖*‖Y‖ := by
  let F := fun A => gibbs H 1 (padL d 0 (n+1) o (m+1) A)
  let G := fun A : Obs d (m+1) => fieldValue η β f A
  have hxy : ‖F (X*Y) - G (X*Y)‖ ≤ ε * (‖X‖ * ‖Y‖) :=
    (h _).trans (mul_le_mul_of_nonneg_left (norm_mul_le ..) he)
  have hy : ‖F Y‖ ≤ ‖Y‖ :=
    (norm_gibbs_le _ _ _ hH).trans (Kpz.Experiment.norm_padL_le ho _ _)
  rw [connected,fieldConnected,← padL_mul ho]
  change ‖F (X*Y) - F X * F Y - (G (X*Y) - G X * G Y)‖ ≤ _
  rw [show F (X*Y) - F X * F Y - (G (X*Y) - G X * G Y) =
    (F (X*Y) - G (X*Y)) - (F X - G X) * F Y - G X * (F Y - G Y) by ring]
  have h₁ : ‖(F X-G X)*F Y‖ ≤ ε * ‖X‖ * ‖Y‖ :=
    (norm_mul_le ..).trans (mul_le_mul (h X) hy (norm_nonneg _) (by positivity))
  have h₂ : ‖G X*(F Y-G Y)‖ ≤ ‖X‖ * (ε * ‖Y‖) :=
    (norm_mul_le ..).trans (mul_le_mul (field_norm η β X hf hf') (h Y)
      (norm_nonneg _) (norm_nonneg _))
  refine (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans
    (add_le_add hxy h₁)) h₂).trans_eq ?_)
  ring

theorem measurement (h : FieldWindowError η β f H o m ε) (hH : Hᴴ = H)
    (ho : o+(m+1) ≤ n+1) (he : 0 ≤ ε) (X Y : Obs d (m+1))
    (Z : Obs d (n+1)) {δ : ℝ} (hz : ‖Z - padL d 0 (n+1) o (m+1) Y‖ ≤ δ) :
    ‖connected H 1 (padL d 0 (n+1) o (m+1) X) Z -
      fieldConnected η β f X Y‖ ≤ 2*‖X‖*δ + 3*ε*‖X‖*‖Y‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (connected H 1 (padL d 0 (n+1) o (m+1) X) (padL d 0 (n+1) o (m+1) Y)) _).trans
      (add_le_add ?_ (h.pair hf hf' hH ho he X Y))
  rw [← connected_sub_second]
  exact (norm_connected _ _ hH _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (Kpz.Experiment.norm_padL_le ho _ _) (by norm_num))
    hz (norm_nonneg _) (by positivity))

end FieldWindowError

def bulkConnected (η : Bond d) (β : ℝ) (X Y : Obs d (m+1)) : ℂ :=
  bulkValue η β (X*Y) - bulkValue η β X * bulkValue η β Y

theorem bulk_norm (η : Bond d) (β : ℝ) (A : Obs d (m+1)) :
    ‖bulkValue η β A‖ ≤ ‖A‖ := by
  simpa only [fieldValue_zero] using field_norm η β A (conserves_zero _) conjTranspose_zero

/-- The offset and the number of bonds of a subinterval are
specified in the ambient open or periodic interval. -/
def WindowError (η : Bond d) (β : ℝ) (H : Obs d (n+1)) (o m : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Obs d (m+1),
    ‖gibbs H β (padL d 0 (n+1) o (m+1) A) - bulkValue η β A‖ ≤ ε * ‖A‖

theorem WindowError.chain (B : Buffer M) (hβ : correctionBound η β ≤ M)
    (hl : 3*r+2 ≤ o) (hr : o+m+(3*r+1) ≤ n) :
    WindowError η β (bondEnergy η (univ : Finset (Fin n))) o m
      (2*B.change * (B.q⁻¹)^r) := by
  intro A
  have h := window_error η β A B hβ hl (show 3*r+1 ≤ n-(o+m) by omega)
  rw [window_eq _ _ _ (show o+m+(n-(o+m))=n by omega),HZ_all] at h
  rw [inv_pow,mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (pow_pos B.qpos _)]
  exact h

end Kpz.ThermalState
