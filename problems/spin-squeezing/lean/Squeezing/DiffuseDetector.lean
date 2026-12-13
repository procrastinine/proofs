module

public import Squeezing.DiffuseShear

@[expose] public section

/-!
# Readout in an arbitrary transverse direction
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
open Parity HybridProduct GraphCost
variable {K : Op N} {T : Mat N} {L : ℝ}

def detector (ρ : Op N) (u v : ℝ) := 2 * prepared ρ (transverse N u v) / Real.sqrt N

theorem detector_pos (ρ : Op N) (u v : ℝ) : 0 ≤ detector ρ u v := by
  unfold detector
  exact div_nonneg (mul_nonneg (by norm_num) prepared_nonneg) (Real.sqrt_nonneg _)

theorem detector_sq {ρ : Op N} (hρ : 0 ≤ ρ) (u v : ℝ) :
    detector ρ u v ^ 2 = 4/(N:ℝ) * mean ρ ((transverse N u v)^2) := by
  have he : star (transverse N u v) = transverse N u v :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (transverse_symmetric u v)
  rw [detector,div_pow,mul_pow,Real.sq_sqrt (by positivity),prepared_sq hρ,he,←sq]
  ring

theorem initial_noise (hn : 2 ≤ N) (hp : 0 ≤ p) (hu : p ≤ 1) (u v : ℝ) :
    mean (state N p 0) ((transverse N u v)^2) = N/4 * (u^2+v^2) := by
  obtain ⟨n,rfl⟩ : ∃ n, N = n+2 := ⟨N-2,by omega⟩
  have h := (signs (n+2) hp hu).covariance 0 u v
  simpa [state,Mixed.noise,mean_transverse,Mixed.excess,Mixed.shear,particles] using h

theorem detector_initial (hn : 2 ≤ N) (hp : 0 ≤ p) (hu : p ≤ 1) (u v : ℝ) :
    detector (state N p 0) u v = Real.sqrt (u^2+v^2) := by
  have hN : 0 < N := by omega
  apply (sq_eq_sq₀ (detector_pos _ _ _) (Real.sqrt_nonneg _)).mp
  rw [detector_sq (product_density _ hp hu).positive,initial_noise hn hp hu,
    Real.sq_sqrt (by positivity)]
  field_simp

theorem output_centered (hn : 2 ≤ N) (h : H.toLinearMap.IsSymmetric)
    (hc : Commute H (jz N)) (hf : ∀ v, allX N (H v) = H (allX N v))
    (hp : 0 ≤ p) (hu : p ≤ 1) (t : ℝ) : Centered (output H p t) := by
  have d := product_density N hp hu
  have hz (u v : ℝ) : mean (output H p t) (transverse N u v) = 0 := by
    rw [output,Pointer.after_mean]
    exact odd_mean hf (fun x => allX_transverse u v x) _ _
  refine ⟨by omega,Pointer.after_positive d.positive _,Pointer.after_trace d.trace
    (propagator_unitary h t),hz 1 0,?_,?_⟩
  · rw [←PathQuench.transverse_z,hz]
  rw [output,Pointer.after_mean,translate_unchanged h (hc.pow_right 2),
    ←PathQuench.transverse_z,initial_noise hn hp hu]
  ring

theorem detector_plane {ρ : Op N} {q : ℝ} (h : Centered ρ) :
    Witness ρ q ↔ magnetization ρ ≠ 0 ∧
      ∃ u v, u^2+v^2 = 1 ∧ detector ρ u v^2 ≤ q * magnetization ρ^2 := by
  simp only [witness_plane_general h.size h.y h.z,detector_sq h.positive,transverse_normalized]

theorem shear_difference (h : H.toLinearMap.IsSymmetric) (hc : Commute H (jz N))
    (p d t u v : ℝ) :
    translate H (transverse N u v) t - transverse N u (shear p d t * u + v) =
      (u:ℂ) • slip H p d t := by
  rw [transverse_split N u v,transverse_split N u (shear p d t * u + v),translate_add,translate_smul,translate_smul,
    translate_unchanged h hc,slip]
  unfold jy
  push_cast
  rw [smul_sub,smul_sub,smul_smul]
  module

theorem detector_change (h : H.toLinearMap.IsSymmetric) (hc : Commute H (jz N))
    (hp : 0 ≤ p) (hu : p ≤ 1) (d t u v : ℝ) :
    |detector (output H p t) u v - detector (state N p 0) u (shear p d t*u+v)| ≤
      2 * prepared (state N p 0) (slip H p d t) / Real.sqrt N * |u| := by
  have hs := (product_density N hp hu).positive
  rw [detector,detector,output,Pointer.after_rms h,←sub_div,←mul_sub,abs_div,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (prepared_reverse hs)
    (by norm_num : (0:ℝ) ≤ 2)) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [shear_difference h hc,prepared_smul hs,Complex.norm_real,Real.norm_eq_abs]
  ring

end Squeezing.DiffuseSpin
