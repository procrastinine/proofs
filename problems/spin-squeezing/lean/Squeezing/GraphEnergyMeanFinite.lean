module

public import Squeezing.GraphEnergyMeanSignal
public import Squeezing.GraphCostPure

@[expose] public section

/-!
# Exact finite-volume energy matching on hollow graphs

The fully polarized product has a nonzero all-up coefficient. The
corresponding energy is strictly higher than the mean whenever Jz < J,
so a lower spectral level exists as well. This proves finite-temperature
crossings even at unit polarization and without a spectral gap.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GraphDynamics Exchange
variable {N : ℕ} {P : Mat N} {c J Jz p : ℝ}

theorem base_zero (H : Op N) (hs : H.toLinearMap.IsSymmetric) :
    base H 0 = Mixed.state N 0 0 := by
  have hz (A : Op N) : (0:ℂ) • A = 0 := by ext v; simp [smul_apply]
  have hh := product_exp N 0
  simp only [Real.tanh_zero,Real.cosh_zero,Complex.ofReal_one,mul_one,mul_zero,
    Complex.ofReal_zero,hz,NormedSpace.exp_zero] at hh
  rw [base,Ward.root_sq hs,Complex.ofReal_zero,neg_zero,hz,NormedSpace.exp_zero,
    trace_identity,hh]

theorem infinite_temperature (h : Regular P c) (J Jz : ℝ) :
    gibbs (xxz 0 J Jz P) (xxz 0 J Jz P) 0 = 0 := by
  rw [←base_mean (ferro_symm _ _ _),base_zero _ (ferro_symm _ _ _),product_energy h]
  ring

theorem polarized_energy (h : Regular P c) (J Jz : ℝ) :
    expval (xxz 0 J Jz P) (plusX N) = -(N:ℝ)*J/8 := by
  have he := product_energy h 1 J Jz
  rw [←GraphCost.initial,mean,projector_trace,one_pow,mul_one] at he
  exact he

def topCoord (N : ℕ) := PiLp.projₗ (𝕜:=ℂ) 2 (fun _ : Config N => ℂ) (fun _ => true)

theorem top_pair_xy (v : Space N) {i j : Fin N} (h : i ≠ j) :
    topCoord N ((site X i * site X j) v) + topCoord N ((site Y i * site Y j) v) = 0 := by
  change (site X i (site X j v)) (fun _ => true) +
    (site Y i (site Y j v)) (fun _ => true) = 0
  simp [site,PiLp.smul_apply,X,Y,sign,h.symm]
  ring_nf
  simp [Complex.I_sq]

theorem top_pair_z (v : Space N) (i j : Fin N) :
    topCoord N ((site Z i * site Z j) v) = topCoord N v / 4 := by
  change (site Z i (site Z j v)) (fun _ => true) = v (fun _ => true) / 4
  simp [site,PiLp.smul_apply,Z,sign]
  ring

theorem top_xy (h : Regular P c) (v : Space N) :
    topCoord N (component X P v) + topCoord N (component Y P v) = 0 := by
  simp only [component,sum_apply,smul_apply,map_sum,map_smul,
    smul_eq_mul,←Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [←mul_add]
  rcases eq_or_ne i j with he|he
  · rw [he,h.hollow,Complex.ofReal_zero,zero_mul]
  rw [top_pair_xy v he,mul_zero]

theorem top_z (h : Regular P c) (v : Space N) :
    topCoord N (component Z P v) = N*(topCoord N v/4) := by
  simp only [component,sum_apply,smul_apply,map_sum,map_smul,
    smul_eq_mul,top_pair_z,←Finset.sum_mul,←Complex.ofReal_sum,h.rows,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Complex.ofReal_one,mul_one]

theorem top_energy (h : Regular P c) (J Jz : ℝ) (v : Space N) :
    topCoord N (xxz 0 J Jz P v) = ((-(N:ℝ)*Jz/8:ℝ):ℂ)*topCoord N v := by
  simp only [xxz,V,component_scale,sub_apply,add_apply,
    zero_apply,smul_apply,map_sub,map_zero,map_smul,map_add,smul_eq_mul,
    ←mul_add,top_xy h,top_z h]
  push_cast
  ring

theorem polarized_trial (h : Regular P c) (hn : 0 < N) (hj : Jz < J) :
    ∃ g : Space N, ‖g‖=1 ∧ expval (xxz 0 J Jz P) g < -(N:ℝ)*J/8 := by
  obtain ⟨b,E,he⟩ := eigenbasis _ (ferro_symm J Jz P)
  have hcard : (0:ℝ) < Fintype.card (Config N) := by exact_mod_cast Fintype.card_pos
  have hx : topCoord N (plusX N) ≠ 0 := by
    change (((Real.sqrt (Fintype.card (Config N):ℝ))⁻¹:ℝ):ℂ) ≠ 0
    exact_mod_cast (by positivity : (Real.sqrt (Fintype.card (Config N):ℝ))⁻¹ ≠ 0)
  rw [←b.sum_repr (plusX N),map_sum] at hx
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  rw [map_smul,b.repr_apply_apply,smul_eq_mul] at hi
  have hp := top_energy h J Jz (b i)
  rw [he,map_smul,smul_eq_mul] at hp
  have ht : E i = -(N:ℝ)*Jz/8 :=
    Complex.ofReal_injective (mul_right_cancel₀ (right_ne_zero_of_mul hi) hp)
  have hl : expval (xxz 0 J Jz P) (plusX N) < E i := by
    rw [polarized_energy h,ht]
    linarith only [mul_lt_mul_of_pos_left hj (show (0:ℝ) < N by exact_mod_cast hn)]
  obtain ⟨j,hj'⟩ := lower_level he _ (plusX_norm N) i hl
    (sq_pos_of_pos (norm_pos_iff.mpr (left_ne_zero_of_mul hi)))
  rw [polarized_energy h] at hj'
  exact ⟨b j,b.norm_eq_one j,(level_expval _ _ _ (b.norm_eq_one _) (he j)).trans_lt hj'⟩

theorem finite_crossing (h : Regular P c) (hn : 0 < N) (hJ : 0 < J) (hj : Jz < J)
    (h₀ : p ≠ 0) (h₁ : |p| ≤ 1) :
    ∃! β, 0 < β ∧ gibbs (xxz 0 J Jz P) (xxz 0 J Jz P) β =
      mean (Mixed.state N p 0) (xxz 0 J Jz P) := by
  rw [product_energy h]
  apply value_crossing (ferro_symm _ _ _)
  · rw [infinite_temperature h,neg_mul,neg_mul,neg_div]
    exact neg_neg_of_pos (by positivity)
  obtain ⟨g,hg,hl⟩ := polarized_trial h hn hj
  refine ⟨g,hg,hl.trans_le ?_⟩
  have hs := sq_le_sq.mpr (show |p| ≤ |(1:ℝ)| by simpa using h₁)
  linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (N:ℝ)*J)]

end Squeezing.GraphEnergy.MeanField
