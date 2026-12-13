module

public import Squeezing.GraphEnergyUniformScale

@[expose] public section

/-!
# Transport of the discounted logarithm
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {P x y z W : Mat N} {A : Single}
  {J Jz β m c u v r a b t w q z₀ δ η D κ : ℝ}
open GraphDynamics Layer.Thermal
open ProductEnergy (rms spinLog)
open WeightedTorque (bracket bracket_norm ad_scale_left)
variable {B : Single} {γ : ℝ}

theorem discount_product (h : Regular P 0) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hm : Phase (β*J/2) m) (hp : 0 < m) :
    let u := β*J/2
    let θ := reduced J β (reserve N (2*m))
    rms (state N (2*m) 0) (origin N u m - ((-θ:ℝ):ℂ) • xxz 0 J Jz P) ≤
      (9*u+6)*initialRate P (2*m) := by
  obtain ⟨d⟩ := product_log_frame N hm
  have hu := hm.positive
  have hJ := hz.trans_lt hj
  have he : rms (state N (2*m) 0)
      (origin N (β*J/2) m - ((-β:ℝ):ℂ) • xxz 0 J Jz P) ≤
      9*(β*J/2)*initialRate P (2*m) := by
    have hx := mismatch_sq h hm hu.le (by positivity : 0 ≤ β*Jz/2) (by gcongr)
    rw [←score_eq]
    have hr := zero_lt_one.trans_le (actual_one P (2*m))
    apply (sq_le_sq₀ Ward.prepared_nonneg (by positivity)).mp
    unfold mismatch at hx
    change rms _ _ ^ 2 ≤ _
    unfold origin
    linarith only [hx,mul_le_mul_of_nonneg_left (actual_square P (2*m)) (sq_nonneg (β*J/2)),
      mul_nonneg (sq_nonneg (β*J/2)) (sq_nonneg (initialRate P (2*m)))]
  have hk := (reserve_one N (2*m)).trans (show 1 ≤ β*J/2 by linarith only [hm.ordered_iff.mp hp])
  have hh := discount_norm d.density hu (reserve_pos N (2*m)) hk
    (reserve_bound N m) (origin_moment hm N) he (actual_one _ _)
  rw [smul_smul,←Complex.ofReal_mul,mul_neg] at hh
  exact hh

theorem discount_transport {U : Op N} (h : Regular P 0) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hm : Phase (β*J/2) m) (hp : 0 < m)
    (hu : U ∈ unitary (Op N)) (hc : Commute U (xxz 0 J Jz P)) :
    let ρ := evolve U (state N (2*m) 0)
    let θ := reduced J β (reserve N (2*m))
    let u := β*J/2
    ∃ L : Op N, Nonempty (ProductEnergy.Frame ρ L) ∧
      rms ρ (L + ((N*pressure u m:ℝ):ℂ) • (1:Op N) - ((-θ:ℝ):ℂ) • xxz 0 J Jz P) ≤
      (9*u+6)*initialRate P (2*m) := by
  obtain ⟨d⟩ := product_log_frame N hm
  refine ⟨_,⟨d.transport hu⟩,?_⟩
  rw [rms_conserved hu (commute_scale hc _)]
  exact discount_product h hz hj hβ hm hp

end Squeezing.GraphEnergy.Sharp
