module

public import Squeezing.DiffuseSmallInput

@[expose] public section

/-!
# Optimal threshold over all times up to the logarithmic observation time
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
variable {n : ℕ → ℕ} {ρ : ∀ i, Op (n i)} {r s e : ℕ → ℝ}
open GraphDynamics GraphEnergy.MeanField
variable {P : ∀ i, Mat (n i)} {c Jz β : ℝ}

def expense (J Jz : ℝ) := 2 * prefactor |J-Jz| * |J-Jz|

theorem sample_budget (g : Diffuse P c) (J Jz : ℝ) :
    ∀ᶠ i in atTop, xxzError (P i) J Jz (sampleTime (P i) J Jz) *
      sampleTime (P i) J Jz ≤ expense J Jz := by
  have hj : 0 ≤ 2*|J| := by positivity
  filter_upwards [g.regular,g.growing.eventually (eventually_gt_atTop 0),
    (duration_top g 2 hj (abs_nonneg (J-Jz))).eventually (eventually_ge_atTop 0)]
    with i hi hn ht
  have hw := width_pos hi hn
  have hs : sampleTime (P i) J Jz ≤ (width (P i))⁻¹ := by
    rw [sampleTime,duration,div_le_iff₀ (exponent_pos _ hj (abs_nonneg _))]
    refine ((Real.log_le_sub_one_of_pos (by positivity : 0 < (width (P i))⁻¹)).trans
      (sub_le_self _ zero_le_one)).trans ?_
    apply le_mul_of_one_le_right (by positivity)
    unfold exponent
    linarith only [speed_pos (max 2 2) (add_nonneg hj (abs_nonneg (J-Jz)))]
  rw [xxzError,sampleTime,duration_error hi hn _ _ hj ht]
  exact (mul_le_mul_of_nonneg_left hs
    (by unfold prefactor;positivity : 0 ≤ 2*prefactor |J-Jz| * |J-Jz| * width (P i))).trans_eq
    (by rw [mul_assoc,mul_inv_cancel₀ hw.ne',mul_one];rfl)

theorem window_iff (g : Diffuse P c) (hd : Jz ≠ J) (hl : ∀ᶠ i in atTop, 0 ≤ r i)
    (hu : ∀ᶠ i in atTop, r i ≤ 1) {t : ℕ → ℝ}
    (ht : ∀ᶠ i in atTop, t i ∈ Set.Icc 0 (sampleTime (P i) J Jz)) :
    Vanishing (fun i => output (xxz 0 J Jz (P i)) (r i) (t i)) ↔
      Tendsto (fun i => t i * r i^2) atTop atTop := by
  have hj : 0 ≤ 2*|J| := by positivity
  have he : Tendsto (fun i => xxzError (P i) J Jz (sampleTime (P i) J Jz)) atTop (𝓝 0) :=
    window_error g (J-Jz) 2 hj
  refine threshold (sub_ne_zero.mpr hd.symm) ?_ hl hu (ht.mono fun _ h => h.1) he
    (C:=expense J Jz) ?_
  · filter_upwards [g.regular,g.growing.eventually (eventually_ge_atTop 2),hl,hu,ht]
      with i hi hn hp hv hh
    exact (xxz_estimate hn hi hp hv J Jz _).grow (error_mono _ hj (abs_nonneg _) _ _
      ((abs_of_nonneg hh.1).le.trans (hh.2.trans (le_abs_self _))))
  filter_upwards [ht,sample_budget g J Jz] with i hi hh
  exact (mul_le_mul_of_nonneg_left hi.2 (error_pos _ _ (abs_nonneg _) _ _ _)).trans hh

theorem sample_iff (g : Diffuse P c) (hd : Jz ≠ J) (hl : ∀ᶠ i in atTop, 0 ≤ r i)
    (hu : ∀ᶠ i in atTop, r i ≤ 1) :
    Vanishing (fun i => output (xxz 0 J Jz (P i)) (r i) (sampleTime (P i) J Jz)) ↔
      Tendsto (fun i => sampleTime (P i) J Jz * r i^2) atTop atTop := by
  refine window_iff g hd hl hu ?_
  filter_upwards [(duration_top g 2 (by positivity : 0 ≤ 2*|J|) (abs_nonneg (J-Jz))).eventually
    (eventually_ge_atTop 0)] with i hi
  exact ⟨hi,le_rfl⟩

end Squeezing.DiffuseSpin
