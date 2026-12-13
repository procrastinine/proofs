module

public import Squeezing.DiffuseCeiling

@[expose] public section

/-!
# A finite bound on the error in matching the Gibbs energy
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

def energyRadius (T : Mat N) (J Jz β : ℝ) :=
  (-2/J) * gibbs (xxz 0 J Jz T) (xxz 0 J Jz T) β / N

def matchingCost (B : ℝ) := 4 * (tiltCost B + volumeCost B)

theorem energy_tilt (ht : Regular T 0) (hn : 0 < N) (hw : width T ≤ 1)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m)
    (ha : 0 ≤ β*J/2+a) (hb : β*J/2+a ≤ B) (hb' : β*J/2 ≤ B) :
    a*(energyRadius T J Jz β - m^2) ≤ tiltCost B*a^2 + volumeCost B * width T := by
  have hJ := hz.trans_lt hj
  let y := β+2*a/J
  have he : y*J/2 = β*J/2+a := by unfold y; field_simp
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_left
    (show 0 ≤ y*J by linarith only [he,ha]) hJ
  have hv : 0 ≤ y*Jz/2 := by positivity
  have hu : y*Jz/2 ≤ β*J/2+a := by
    rw [←he]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj.le hy) (by norm_num)
  have hh := tilted_upper ht hn hw hm hv hu hb hb' _ (gibbs_density (ferro_symm J Jz T) β)
  have hl := pressure_lower ht hm Jz
  rw [pressure_id,score_eq,mean_scale,base_mean (ferro_symm _ _ _)] at hl
  rw [←he,score_eq,mean_scale,base_mean (ferro_symm _ _ _)] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
  have he' : N * energyRadius T J Jz β = (-2/J) * gibbs (xxz 0 J Jz T) (xxz 0 J Jz T) β :=
    mul_div_cancel₀ _ (by positivity)
  rw [show y = β + (-a)*(-2/J) by unfold y;ring] at hh
  linarith only [hh,hl,congrArg (fun z => a*z) he']

theorem energy_control (ht : Regular T 0) (hn : 0 < N) (hw : width T ≤ 1)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m)
    (hl : Real.sqrt (width T) ≤ β*J/2) (hb : β*J/2+1 ≤ B) :
    |4*energyRadius T J Jz β - 4*m^2| ≤ matchingCost B * Real.sqrt (width T) := by
  have hw' := width_pos ht hn
  have hx := Real.sqrt_pos.mpr hw'
  have hs : Real.sqrt (width T) ≤ 1 := by simpa using Real.sqrt_le_sqrt hw
  have he := energy_tilt ht hn hw hz hj hm (B:=B) (a:=Real.sqrt (width T))
    (by linarith only [hl,hx]) (by linarith only [hs,hb]) (by linarith only [hb])
  have he' := energy_tilt ht hn hw hz hj hm (B:=B) (a:=-Real.sqrt (width T))
    (by linarith only [hl]) (by linarith only [hx,hb]) (by linarith only [hb])
  rw [Real.sq_sqrt hw'.le] at he
  rw [neg_sq,Real.sq_sqrt hw'.le] at he'
  have ht' : matchingCost B * Real.sqrt (width T) * Real.sqrt (width T) =
      4 * (tiltCost B + volumeCost B) * width T := by
    rw [mul_assoc,←sq,Real.sq_sqrt hw'.le];rfl
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_right _ hx <;> linarith only [he,he',ht']

def Exact (T : Mat N) (J Jz β p : ℝ) :=
  mean (Mixed.state N p 0) (xxz 0 J Jz T) = gibbs (xxz 0 J Jz T) (xxz 0 J Jz T) β

theorem product_control (ht : Regular T 0) (hn : 0 < N) (hw : width T ≤ 1)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m)
    (hl : Real.sqrt (width T) ≤ β*J/2) (hb : β*J/2+1 ≤ B)
    (h : Exact T J Jz β p) :
    |p^2 - 4*m^2| ≤ matchingCost B * Real.sqrt (width T) := by
  have he := energy_control ht hn hw hz hj hm hl hb
  have hJ := hz.trans_lt hj
  have he' : 4 * energyRadius T J Jz β = p^2 := by
    unfold Exact at h
    rw [energyRadius,←h,product_energy ht]
    field_simp
    ring
  rwa [he'] at he

end Squeezing.DiffuseSpin
