module

public import Squeezing.DiffuseFineEnergy
public import Squeezing.DiffuseThermalWindow
public import Squeezing.PolarizationCrossover

@[expose] public section

/-!
# Transfer of the transition law to an exactly energy-matched product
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
open Layer.Thermal
open Velocity.Pointer hiding slope
variable {u v x b : ℝ} {T : Mat N}
variable {B m a : ℝ}
open HybridGibbs

variable {γ d f M : ℕ → ℝ}

theorem exact_radius (ht : Regular T 0) (hn : 0 < N) (hJ : 0 < J)
    (h : Exact T J Jz β p) : p^2 = 4*energyRadius T J Jz β := by
  unfold Exact at h
  rw [energyRadius,←h,product_energy ht]
  field_simp
  ring

theorem phase_path (hJ : 0 < J) (hβ : 0 < β) (hγ : Tendsto γ atTop (𝓝 β)) :
    ∃ M : ℕ → ℝ, ∀ᶠ k in atTop, Phase (γ k*J/2) (M k) := by
  have hh (k : ℕ) : ∃ w, 0 < γ k → Phase (γ k*J/2) w := by
    by_cases hk : 0 < γ k
    · obtain ⟨w,hw⟩ := phase_exists (half_pos (mul_pos hk hJ))
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun h => (hk h).elim⟩
  choose w hw using hh
  exact ⟨w,(hγ.eventually_const_lt hβ).mono fun i hi => hw i hi⟩

theorem fine_match (g : Diffuse P c) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hγ : Tendsto γ atTop (𝓝 β))
    (hm : ∀ᶠ k in atTop, Phase (γ k*J/2) (M k))
    (he : ∀ᶠ k in atTop, Exact (P k) J Jz (γ k) (f k))
    (hd : ∀ᶠ k in atTop, 0 ≤ d k)
    (hs : Tendsto (fun k => resolution (P k)) atTop (𝓝 0))
    (hw : Tendsto (fun k => d k*resolution (P k)) atTop (𝓝 0)) :
    Tendsto (fun k => d k*(f k^2-4*M k^2)) atTop (𝓝 0) := by
  have hJ := hz.trans_lt hj
  have hu := half_pos (mul_pos hβ hJ)
  have ht := (hγ.mul_const J).div_const 2
  have hl := ht.add hs
  have hr := ht.add hs.neg
  rw [add_zero] at hl
  rw [neg_zero,add_zero] at hr
  let B := β*J/2+1
  have h₁ := Sharp.multiplier_tendsto hu hc hl
  have h₂ := Sharp.multiplier_tendsto hu hc hr
  have hh := ((((h₁.const_add (tiltCost B)).add h₂).const_mul 4).mul hw)
  rw [mul_zero] at hh
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hh
  filter_upwards [g.regular,g.gap,g.growing.eventually (eventually_gt_atTop 0),hm,he,hd,
    hs.eventually_lt ht hu,ht.eventually_le_const (lt_add_one (β*J/2))]
    with k hk hg hn hm' he' hd' hs' hb
  have hq := fine_control hk hg hc hn hz hj hm' hs' hb
  rw [abs_mul,abs_of_nonneg hd',exact_radius hk hn hJ he',
    ←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq
    (show (0:ℝ) ≤ 4 by norm_num)) hd').trans_eq (by unfold correction B;ring)

theorem interior (g : Diffuse P c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hγ : Tendsto γ atTop (𝓝 β)) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ ∀ᶠ k in atTop,
      0 < prepare (P k) J Jz (γ k) ∧ prepare (P k) J Jz (γ k) ≤ u := by
  have hJ := hz.trans_lt hj
  have hB : 0 < β+1 := by positivity
  obtain ⟨m,hm⟩ := phase_exists (half_pos (mul_pos hB hJ))
  obtain ⟨u,hu,hu'⟩ := exists_between (show 2*m < 1 by linarith only [hm.bounds.2])
  have hp : 0 < u := by linarith only [hm.bounds.1,hu]
  have hv : -J*u^2/8 < -J*m^2/2 := by
    have hl := (sq_lt_sq₀ (show 0 ≤ 2*m by linarith only [hm.bounds.1]) hp.le).mpr hu
    linarith only [mul_lt_mul_of_pos_left hl hJ]
  refine ⟨u,hp,hu',?_⟩
  filter_upwards [g.regular,g.growing.eventually (eventually_gt_atTop 0),
    preparation g hz hj hβ hγ,hγ.eventually_le_const (lt_add_one β),
    (g.energy hm hB hz hj.le).eventually_const_lt hv] with i hi hn hh h₁ he
  have hx := he.trans_le (div_le_div_of_nonneg_right
    (energy_antitone (ferro_symm _ _ _) h₁) (Nat.cast_nonneg _))
  have hs := hh.2.2.1
  unfold Exact at hs
  rw [←hs,product_energy hi] at hx
  rw [lt_div_iff₀ (by positivity)] at hx
  refine ⟨hh.1,(sq_le_sq₀ hh.1.le hp.le).mp ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (n i:ℝ)*J by positivity)
  linarith only [hx]

end Squeezing.DiffuseSpin
