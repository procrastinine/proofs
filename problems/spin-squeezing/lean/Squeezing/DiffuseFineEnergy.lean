module

public import Squeezing.GraphEnergyGaussianPressure
public import Squeezing.GraphEnergyGaussianContinuity
public import Squeezing.DiffusePreparation

@[expose] public section

/-!
# Energy matching with the square root of the finite pressure error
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

def correction (u c : ℝ) := Sharp.multiplier u (Sharp.width u c)
def resolution (T : Mat N) := Real.sqrt (Sharp.rate T / N)

theorem correction_nonneg (hu : 0 < u) (c : ℝ) : 0 ≤ correction u c := by
  unfold correction Sharp.multiplier Sharp.sizeFactor Sharp.modeCost Sharp.rowBound
  positivity

theorem resolution_pos (hn : 0 < N) (T : Mat N) : 0 < resolution T :=
  Real.sqrt_pos.mpr (div_pos (zero_lt_one.trans_le (Sharp.rate_one hn _)) (by positivity))

theorem resolution_sq (hn : 0 < N) (T : Mat N) :
    resolution T ^ 2 = Sharp.rate T / N :=
  Real.sq_sqrt (div_nonneg (zero_le_one.trans (Sharp.rate_one hn T)) (Nat.cast_nonneg _))

theorem fine_tilt (ht : Regular T 0) (hg : Gap T c) (hc : 0 < c) (hn : 0 < N)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m)
    (ha : 0 < β*J/2+a) (hb : β*J/2 ≤ B) :
    a*(energyRadius T J Jz β - m^2) ≤ tiltCost B*a^2 +
      correction (β*J/2+a) c * resolution T^2 := by
  have hJ := hz.trans_lt hj
  let y := β+2*a/J
  have he : y*J/2 = β*J/2+a := by unfold y; field_simp
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_left
    (show 0 ≤ y*J by linarith only [he,ha]) hJ
  have hv : 0 ≤ y*Jz/2 := by positivity
  have hu : y*Jz/2+0 ≤ β*J/2+a := by
    rw [add_zero,←he]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj.le hy) (by norm_num)
  obtain ⟨w,hw⟩ := stability hm hb a
  have h₀ : |(0:ℝ)| ≤ Sharp.width (β*J/2+a) c := by
    rw [abs_zero]
    exact (Sharp.width_pos ha hc).le
  have hh := Gaussian.shifted_cap ht hg hn hc ha hv hu (w:=w) (q:=pressure (β*J/2) m +
    a*m^2 + tiltCost B*a^2) (by rw [add_zero]; exact hw) h₀ le_rfl
    _ (gibbs_density (ferro_symm J Jz T) β)
  simp only [Complex.ofReal_zero,Sharp.zero_scale_op,add_zero] at hh
  have hl := pressure_lower ht hm Jz
  rw [pressure_id,score_eq,mean_scale,base_mean (ferro_symm _ _ _)] at hl
  rw [←he,score_eq,mean_scale,base_mean (ferro_symm _ _ _),he] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
  have he' : N * energyRadius T J Jz β = (-2/J) * gibbs (xxz 0 J Jz T) (xxz 0 J Jz T) β :=
    mul_div_cancel₀ _ (by positivity)
  rw [show y = β + (-a)*(-2/J) by unfold y;ring] at hh
  rw [correction,resolution_sq hn,mul_add (N:ℝ),mul_left_comm (N:ℝ) (Sharp.multiplier _ _),
    mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  linarith only [hh,hl,congrArg (fun z => a*z) he']

theorem fine_control (ht : Regular T 0) (hg : Gap T c) (hc : 0 < c) (hn : 0 < N)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m)
    (hl : resolution T < β*J/2) (hb : β*J/2 ≤ B) :
    |energyRadius T J Jz β - m^2| ≤ (tiltCost B + correction (β*J/2+resolution T) c +
      correction (β*J/2 + -resolution T) c) * resolution T := by
  have hp := resolution_pos hn T
  have hx : 0 < β*J/2+resolution T := add_pos hm.positive hp
  have hy : 0 < β*J/2 + -resolution T := by linarith only [hl]
  have hh := fine_tilt ht hg hc hn hz hj hm hx hb
  have hh' := fine_tilt ht hg hc hn hz hj hm hy hb
  apply le_of_mul_le_mul_right _ hp
  rw [show |energyRadius T J Jz β - m^2| * resolution T =
      |(energyRadius T J Jz β - m^2)*resolution T| by rw [abs_mul,abs_of_pos hp]]
  exact abs_le.mpr ⟨by linarith only [hh',mul_nonneg (correction_nonneg hx c) (sq_nonneg (resolution T))],
    by linarith only [hh,mul_nonneg (correction_nonneg hy c) (sq_nonneg (resolution T))]⟩

end Squeezing.DiffuseSpin
