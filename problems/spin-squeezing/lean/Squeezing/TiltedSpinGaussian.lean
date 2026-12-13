module

public import Squeezing.TiltedSpinLie

@[expose] public section

/-!
# The transverse variance and the Gaussian recursion

A macroscopic polarization and square-root bounds on all centered
words make the error in the Gaussian moment recursion of order
one over the square root of the volume. The constant is uniform in
the rotational part of the Hamiltonian.
-/

noncomputable section
namespace Squeezing.TiltedSpin

open ChainOperators Conjecture GuardHilbert HybridCasimir HybridGibbs
open Mixed MixedNoise GraphEnergy.Thermal ProductEnergy ProductEnergy.Collective
open GibbsSymmetry TowerIdentity
open Velocity hiding rms
open GraphCost hiding initial
open Finset
open Complex (I)
open scoped InnerProductSpace

variable {N k l : ℕ} {K T U V σ : Op N} {β J m A a p : ℝ}

variable {B : ℕ → ℝ}

structure Selected (σ : Op N) (m p : ℝ) (B : ℕ → ℝ) : Prop
    extends Localized σ m B, Equilibrium σ p

theorem selected_peak (hn : 0 < N) (hk : Rotational K) (h : Peak K β J m A) :
    Selected (initial K β J m) m (Real.tanh (β*J/2*m)) (wordBound (β*J/2) m A) :=
  { localized hn hk h, equilibrium hk h with }

def variance (m p : ℝ) := m/(2*p)

theorem variance_pos (hm : 0 < m) (hp : 0 < p) : 0 < variance m p := by
  unfold variance
  positivity

def gaussian (v : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | k+2 => ((k:ℝ)+1)*v*gaussian v k

theorem Selected.first (h : Selected σ m p B) : mean σ (dz N^1) = 0 := by
  have he := h.scaled_recurrence 0
  have hz : slope N 0 = 0 := by
    rw [slope,pow_zero,one_mul,mul_one,sub_self]
    apply ContinuousLinearMap.ext
    intro v
    simp
  rw [hz,show mean σ 0 = 0 by simp [mean,basisTrace]] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (mul_pos (by norm_num) h.parameter).ne'

theorem Selected.error (h : Selected σ m p B) (hn : 0 < N) (k : ℕ) :
    |2*p*mean σ (dz N^(k+2)) - ((k:ℝ)+1)*m*mean σ (dz N^k)| ≤
      ((k:ℝ)+1)*B (k+1)*ε N := by
  let D := (m:ℂ) • (1:Op N)+(ε N:ℂ) • dx N m
  have hi (i : ℕ) (hi : i ∈ range (k+1)) :
      |mean σ (dz N^i*D*dz N^(k-i)) - m*mean σ (dz N^k)| ≤ ε N * B (k+1) := by
    have hi' : i ≤ k := by simpa using hi
    have hw : Monomial m (k+1) (dz N^i*dx N m*dz N^(k-i)) := by
      have hh := ((mono_z N m i).mul (mono_x N m)).mul (mono_z N m (k-i))
      rwa [show i+1+(k-i) = k+1 by omega] at hh
    dsimp only [D]
    rw [mul_add,add_mul,mul_scalar,mul_scalar,mul_one,scalar_mul,scalar_mul,←pow_add,
      Nat.add_sub_of_le hi',mean_add,mean_scale,mean_scale,add_sub_cancel_left,abs_mul,
      abs_of_nonneg (eps_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h.mean_bound hn hw) (eps_nonneg _)
  have hh := (abs_sum_le_sum_abs _ (range (k+1))).trans (sum_le_sum hi)
  rw [sum_sub_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hh
  rw [←h.scaled_recurrence (k+1),slope_formula hn m,←Fin.sum_univ_eq_sum_range,
    Pointer.mean_sum]
  rw [←Fin.sum_univ_eq_sum_range] at hh
  simpa only [D,mul_assoc,mul_comm (ε N)] using hh

theorem Selected.step (h : Selected σ m p B) (hn : 0 < N) (k : ℕ) :
    |mean σ (dz N^(k+2)) - ((k:ℝ)+1)*variance m p*mean σ (dz N^k)| ≤
      (((k:ℝ)+1)*B (k+1)/(2*p))*ε N := by
  have hp := h.parameter
  apply le_of_mul_le_mul_left _ (show 0 < 2*p by positivity)
  rw [←abs_of_pos (show 0 < 2*p by positivity),←abs_mul,abs_of_pos (show 0 < 2*p by positivity)]
  have hh := h.error hn k
  unfold variance
  field_simp
  exact hh

end Squeezing.TiltedSpin
