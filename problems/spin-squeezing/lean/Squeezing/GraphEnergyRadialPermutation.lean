module

public import Squeezing.GraphEnergyRadialCoupling
public import Squeezing.RadiusCellSpin

@[expose] public section

/-!
# Uniform comparison on permutation invariant observables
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

open HybridQuench GibbsSymmetry
variable {D : Op N} {i j k l : Fin N}

theorem spatial_trace (hD : SpatiallyInvariant D) (A : Single) (p : Equiv.Perm (Fin N))
    (i j : Fin N) :
    mean D (site A (p i) * site A (p j)) = mean D (site A i * site A j) := by
  have hi : permutation p⁻¹ * permutation p = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    change permute p⁻¹ (permute p v) = v
    rw [←permute_mul,inv_mul_cancel,permute_one]
  have he : site A (p i)*site A (p j)*permutation p =
      permutation p * (site A i * site A j) := by
    apply ContinuousLinearMap.ext
    intro v
    change site A (p i) (site A (p j) (permute p v)) = permute p (site A i (site A j v))
    rw [Radius.Cells.site_relabel,Radius.Cells.site_relabel]
  have hr : permutation p * permutation p⁻¹ = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    change permute p (permute p⁻¹ v) = v
    rw [←permute_mul,mul_inv_cancel,permute_one]
  unfold Mixed.mean
  calc
    _ = (basisTrace (D * (site A (p i)*site A (p j)*permutation p) * permutation p⁻¹)).re := by
      rw [mul_assoc D,mul_assoc _ (permutation p),hr,mul_one]
    _ = _ := by
      rw [he,←mul_assoc D,←(hD p).eq,cyclic _ (permutation p⁻¹),←mul_assoc,
        ←mul_assoc (permutation p⁻¹) (permutation p) D,hi,one_mul]

theorem site_variance (D : Op N) (ha : Axis A) (i : Fin N) :
    mean D (site A i * site A i) = mean D 1 / 4 := by
  rw [ha.site_square,show (1/4:ℂ) = ((1/4:ℝ):ℂ) by norm_num,mean_scale]
  ring

theorem pair_lower (hD : 0 ≤ D) (ha : Axis A) (i j : Fin N) :
    -(mean D 1)/4 ≤ mean D (site A i * site A j) := by
  have hh := mean_star_mul_nonneg hD (site A i + site A j)
  have he : Commute (site A i) (site A j) := by
    by_cases he : i=j
    · rw [he]
    · exact sites_commute A A he
  rw [star_add (site A i) (site A j),ha.site_star,ha.site_star,add_mul,mul_add,mul_add,←he.eq,
    mean_add,mean_add,mean_add,site_variance _ ha,site_variance _ ha] at hh
  linarith only [hh]

theorem row_comparison (hD : SpatiallyInvariant D) (hd : 0 ≤ D) (ha : Axis A)
    (h : Regular P 0) (i : Fin N) :
    (∑ j, uniform N i j * mean D (site A i * site A j)) ≤
      (∑ j, P i j * mean D (site A i * site A j)) + (N:ℝ)⁻¹*(mean D 1 / 2) := by
  let a := fun j => mean D (site A i * site A j)
  let b := ∑ j, P i j * a j
  have hb : -(mean D 1)/4 ≤ b := by
    calc
      _ = ∑ j, P i j * (-(mean D 1)/4) := by rw [←Finset.sum_mul,h.rows,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pair_lower hd ha i j)
        (h.nonneg le_rfl _ _)
  have he (j) (hj : i ≠ j) : a j = b := by
    calc
      _ = ∑ k, P i k * a j := by rw [←Finset.sum_mul,h.rows,one_mul]
      _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : i = k
        · rw [←hk,h.hollow,zero_mul,zero_mul]
        obtain ⟨p,hi,hk⟩ := pair_perm hj hk
        have hh := spatial_trace hD A p i j
        rw [hi,hk] at hh
        exact congrArg (P i k * ·) hh.symm
  have hn := Fin.pos i
  change (∑ j, uniform N i j * a j) ≤ b + _
  have hj (j) : uniform N i j * a j ≤
      uniform N i j * b + if i=j then (N:ℝ)⁻¹*(mean D 1/2) else 0 := by
    by_cases h' : i=j
    · rw [ite_eq_left h',←h',uniform_apply,←mul_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show a i = mean D 1 / 4 from site_variance _ ha i]
      linarith only [hb]
    rw [he j h',ite_eq_right h',add_zero]
  refine (Finset.sum_le_sum fun j _ => hj j).trans_eq ?_
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,uniform_rows hn,one_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem component_comparison (hD : SpatiallyInvariant D) (hd : 0 ≤ D) (ha : Axis A)
    (h : Regular P 0) (hn : 0 < N) :
    mean D (component A (uniform N)) ≤ mean D (component A P) + mean D 1 / 2 := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => row_comparison hD hd ha h i
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  simp only [component,mean_sum,mean_scale]
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←mul_assoc,mul_inv_cancel₀ hN.ne',one_mul] using hh

theorem coupling_comparison (hD : SpatiallyInvariant D) (hd : 0 ≤ D)
    (h : Regular P 0) (hn : 0 < N) (hJ : 0 ≤ J) (hz : 0 ≤ Jz) :
    mean D (coupling (uniform N) J Jz) ≤ mean D (coupling P J Jz) +
      (2*J+Jz)/2 * mean D 1 := by
  simp only [generator,plane,mean_add,mean_scale]
  linarith only [mul_le_mul_of_nonneg_left (component_comparison hD hd x_axis h hn) hJ,
    mul_le_mul_of_nonneg_left (component_comparison hD hd y_axis h hn) hJ,
    mul_le_mul_of_nonneg_left (component_comparison hD hd z_axis h hn) hz]


end Squeezing.GraphEnergy.Radial
