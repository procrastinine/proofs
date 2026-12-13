module

public import Squeezing.GraphEnergyRadialShort
public import Squeezing.GraphEnergySharpCritical
public import Squeezing.GraphEnergyVolumeLower

@[expose] public section

/-!
# Normalized charge bounds throughout the critical window
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField Sharp
open WeightedTorque (bound_single bounds_pair prefactor logZ_bounds mismatch_thermal)
open HybridGibbs Mixed MixedNoise Velocity.Pointer ProductEnergy GraphDynamics
open Layer.Thermal (pressure Ordered)
variable {P : Mat N} {A : Single} {u v c m J Jz β t : ℝ}

open RotationSpectrum (Magnet)
open Gaussian (system tailCost)

open Gaussian (charge step level)
open GraphSpin (P_hermitian P_idem P_commute P_sum P_level P_casimir)

open Gaussian (step_pos)
variable {C K τ W R : ℝ}

def shortCost (C K c τ : ℝ) := Real.exp (-4 - windowPrice C K c τ)/8

theorem shortCost_pos (C K c τ : ℝ) : 0 < shortCost C K c τ := by
  unfold shortCost
  positivity

def shortCap (C K c τ : ℝ) :=
  let D := Volume.lowerCost + windowPrice C K c τ
  1 + |D| + |D/τ|

theorem shortCap_one (C K c τ : ℝ) : 1 ≤ shortCap C K c τ := by
  unfold shortCap
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)

theorem log_partition (f : (system J Jz P).Frame) (β : ℝ) :
    ProductEnergy.logZ (xxz 0 J Jz P) β = Real.log (f.partition β) :=
  ProductEnergy.logZ_eq f.hE β

theorem partition_le (f : (system J Jz P).Frame) (hw : 0 < W)
    (h : ProductEnergy.logZ (xxz 0 J Jz P) β ≤ N*Real.log 2 + Real.log W + R) :
    f.partition β ≤ 2^N * W * Real.exp R := by
  rw [log_partition f] at h
  have he := Real.exp_le_exp.mpr h
  rwa [Real.exp_log (f.partition_pos β),Real.exp_add,Real.exp_add,Real.exp_log hw,
    Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at he

theorem normalized_short (h : Regular P 0) (hn : 0 < N)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hcost : β*(2*J+Jz)/4 ≤ 4)
    (hw : 0 < W)
    (hp : ProductEnergy.logZ (xxz 0 J Jz P) β ≤
      N*Real.log 2 + Real.log W + windowPrice C K c τ) :
    shortCost C K c τ / W ≤ Mixed.mean (base (xxz 0 J Jz P) β)
      (shortProj N 16 * (band N ^ 2 * component Z (uniform N))) := by
  let f := (system J Jz P).frame
  apply le_of_mul_le_mul_left _ (f.partition_pos β)
  refine le_trans ?_ (short_gibbs h hn hz hj hβ le_rfl)
  refine (mul_le_mul_of_nonneg_right (partition_le f hw hp)
    (div_nonneg (shortCost_pos C K c τ).le hw.le)).trans ?_
  calc
    _ = Real.exp (-4) * 2^N / 8 := by
      rw [shortCost,Real.exp_sub]
      have he := Real.exp_pos (windowPrice C K c τ)
      field_simp
    _ ≤ _ := by gcongr

theorem short_limits (h : Regular P 0) (hg : Gap P c) (hn : 2 ≤ N) (hc : 0 < c)
    (hK : frob P ≤ K) (hC : 0 ≤ C) (hN : (C+2)*step N ≤ 1)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hx : β*J/2 ≤ 2 + C*step N)
    (hy : β*Jz/2+2*τ ≤ 2) (ht : 0 < τ) (ht' : τ ≤ 1) :
    mean (base (xxz 0 J Jz P) β) (casimir N) / (N:ℝ)^2 ≤
        (Volume.lowerCost + windowPrice C K c τ)*step N ∧
      mean (base (xxz 0 J Jz P) β) ((jz N)^2) / (N:ℝ) ≤
        (Volume.lowerCost + windowPrice C K c τ)/τ ∧
      shortCost C K c τ / Volume.width N (β*J/2) ≤
        mean (base (xxz 0 J Jz P) β) (shortProj N 16 * (band N ^ 2 * component Z (uniform N))) := by
  have hn' : 0 < N := by omega
  have hJ := hz.trans_lt hj
  obtain ⟨hp,hs,hq⟩ := critical_limits h hg hn' hc hK hC hN (by positivity : 0 ≤ β*J/2)
    (by positivity : 0 ≤ β*Jz/2) hx hy ht ht' (Volume.lower h hn J Jz β)
  exact ⟨hs,hq,normalized_short h hn' hz hj hβ
    (by linarith only [hN,hx,hy,ht,step_pos hn']) (Volume.width_pos hn' _) hp⟩

theorem short_bounds (h : Regular P 0) (hg : Gap P c) (hn : 2 ≤ N) (hc : 0 < c)
    (hK : frob P ≤ K) (hC : 0 ≤ C) (hN : (C+2)*step N ≤ 1)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hx : β*J/2 ≤ 2 + C*step N)
    (hy : β*Jz/2+2*τ ≤ 2) (ht : 0 < τ) (ht' : τ ≤ 1) :
    mean (base (xxz 0 J Jz P) β) (casimir N) / (N:ℝ)^2 ≤ shortCap C K c τ * step N ∧
      mean (base (xxz 0 J Jz P) β) ((jz N)^2) / (N:ℝ) ≤ shortCap C K c τ ∧
      shortCost C K c τ * step N ≤
        mean (base (xxz 0 J Jz P) β) (shortProj N 16 * (band N ^ 2 * component Z (uniform N))) := by
  have hn' : 0 < N := by omega
  obtain ⟨hs,hq,hb⟩ := short_limits h hg hn hc hK hC hN hz hj hβ hx hy ht ht'
  refine ⟨hs.trans (mul_le_mul_of_nonneg_right ?_ (step_pos hn').le),hq.trans ?_,le_trans ?_ hb⟩
  · exact (le_abs_self _).trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one)
      (abs_nonneg _))
  · exact (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))
  · rw [step,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (shortCost_pos _ _ _ _).le
      (Volume.width_pos hn' _) (Volume.width_le hn' _)


end Squeezing.GraphEnergy.Radial
