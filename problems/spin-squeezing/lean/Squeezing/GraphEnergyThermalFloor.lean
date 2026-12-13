module

public import Squeezing.GraphEnergyThermalFloorAngles

@[expose] public section

/-!
# A finite obstruction to critical thermal squeezing

The only inputs are invariant moments and alignment of the mean spin.
For any state with the required low-spin weight, every transverse
unit readout obeys a lower bound independent of the volume. In
particular this applies to all alignments sharing one Gibbs twirl.
-/

noncomputable section
namespace Squeezing.GraphEnergy.ThermalFloor
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT Ward GraphDynamics GibbsSymmetry
open scoped InnerProductSpace
open Finset
open Gaussian (step step_pos step_sq step_normal)
open Radial (shortProj band cutoff)
open GraphSpin (P_commute P_idem P_hermitian P_mul casimir_P)

variable {N : ℕ} {σ A B : Op N} {K c q u v : ℝ}


theorem band_floor (d : Density σ) (hn : 0 < N) (hK : 0 < K) (hc : 0 < c)
    (hs : step N ≤ c/16)
    (hx : mean σ (jx N)^2/(N:ℝ)^2 ≤ K*step N)
    (hb : c*step N ≤ mean σ (shortProj N 16 * (band N ^ 2 * component Z (uniform N))))
    (hu : |u| ≤ 1/256) (hv : u^2+v^2=1) :
    (c/(64*K)) * mean σ (jx N)^2 ≤ N*mean σ ((transverse N u v)^2) := by
  rw [observed_eq d,le_div_iff₀ (by positivity : (0:ℝ) < N)] at hb
  have he := hb.trans (small_angle d hn hu hv)
  have h₁ : 16 ≤ c * step N * N := by
    have hh := mul_le_mul_of_nonneg_right hs
      (mul_nonneg (step_pos hn).le (Nat.cast_nonneg N))
    linarith only [hh,step_normal hn]
  have h₂ : c * step N * N ≤ 64*mean σ ((transverse N u v)^2) := by
    linarith only [he,h₁]
  have hx' := (div_le_iff₀ (by positivity : (0:ℝ) < (N:ℝ)^2)).mp hx
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hx' hc.le,
    mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ K*N)]

theorem axis_bound (d : Density σ) (hn : 0 < N) (hK : 0 < K) (hc : 0 < c)
    (hs : step N ≤ c/16)
    (hx : mean σ (jx N)^2/(N:ℝ)^2 ≤ K*step N) (hq : mean σ ((jz N)^2)/(N:ℝ) ≤ K)
    (hb : c*step N ≤ mean σ (shortProj N 16 * (band N ^ 2 * component Z (uniform N))))
    (hv : u^2+v^2=1) :
    min (c/(64*K)) (1/(262144*K)) * mean σ (jx N)^2 ≤
      N*mean σ ((transverse N u v)^2) := by
  rcases le_total |u| (1/256) with hu|hu
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (band_floor d hn hK hc hs hx hb hu hv)
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
    (large_angle d hn hK hq hu v)

theorem witness (d : Density σ) (hn : 0 < N) (hK : 0 < K) (hc : 0 < c)
    (hs : step N ≤ c/16)
    (hy : mean σ (jy N) = 0) (hz : mean σ (jz N) = 0)
    (hx : mean σ (jx N)^2/(N:ℝ)^2 ≤ K*step N) (hq : mean σ ((jz N)^2)/(N:ℝ) ≤ K)
    (hb : c*step N ≤ mean σ (shortProj N 16 * (band N ^ 2 * component Z (uniform N))))
    (hw : Mixed.Witness σ q) :
    min (c/(64*K)) (1/(262144*K)) ≤ q := by
  simp only [Mixed.Witness,hy,hz,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hw
  obtain ⟨hm,w,u,v,hunit,horth,hcost⟩ := hw
  have hne : mean σ (jx N) ≠ 0 := fun h => by rw [h] at hm; norm_num at hm
  have hw₀ := (mul_eq_zero.mp horth).resolve_right hne
  subst w
  have ha : ((0:ℝ):ℂ) • jx N = 0 := by
    rw [Complex.ofReal_zero,zero_smul ℂ (jx N)]
  rw [ha,zero_add,noise,transverse_mean,hy,hz,mul_zero,mul_zero,add_zero,
    zero_pow (by decide : 2 ≠ 0),sub_zero] at hcost
  have hv : u^2+v^2=1 := by simpa using hunit
  exact (mul_le_mul_iff_left₀ hm).mp
    ((axis_bound d hn hK hc hs hx hq hb hv).trans hcost)

end Squeezing.GraphEnergy.ThermalFloor
