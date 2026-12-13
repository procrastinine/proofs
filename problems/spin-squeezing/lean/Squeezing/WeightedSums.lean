module

public import Squeezing.WeightedExpense

@[expose] public section

/-!
# Control of the combined test in the actual state
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T D : Op N} {x s t b z C K : ℝ}


namespace Spectrum
variable (a : Spectrum T) {S : ℝ}

def total (f : ℝ → ℝ → ℝ) (S : ℝ) (m : ℕ) :=
  a.eval (fun x => ∑ j ∈ Finset.range m, f (step S j) x)

theorem total_sum (f : ℝ → ℝ → ℝ) (S : ℝ) (m : ℕ) :
    a.total f S m = ∑ j ∈ Finset.range m, a.eval (f (step S j)) :=
  a.sum m (fun j => f (step S j))

theorem mean_eval (σ : Op N) (f : ℝ → ℝ) :
    mean σ (a.eval f) = ∑ i, expval σ (a.v i) * f (a.e i) :=
  Density.mean_eigen a.v (a.action f)

theorem second (d : Frame σ L) :
    rms σ T^2 = ∑ i, expval σ (a.v i) * (a.e i)^2 := by
  have h := a.mean_eval σ (fun x => id x ^2)
  rw [a.square,a.ident] at h
  have ht := a.adjoint id
  rw [a.ident] at ht
  rw [ProductEnergy.rms_eq d.positive,ht,←sq]
  exact h

theorem sum_one (d : Frame σ L) : ∑ i, expval σ (a.v i) = 1 := by
  have h := a.mean_eval σ (fun _ => 1)
  simpa only [a.one,mean_one d.trace,mul_one] using h.symm

theorem mass_bound (hS : 0 < S) (m : ℕ) (d : Frame σ L) :
    rms σ (a.total mass S m) ≤ 8 * rms σ T := by
  have hp : 0 ≤ rms σ (a.total mass S m) := prepared_nonneg
  have ht : 0 ≤ rms σ T := prepared_nonneg
  apply (sq_le_sq₀ hp (by positivity : 0 ≤ 8*rms σ T)).mp
  rw [ProductEnergy.rms_eq d.positive,total,a.adjoint,←sq,←a.square,a.mean_eval,mul_pow,
    a.second d,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm ((8:ℝ)^2)]
  apply mul_le_mul_of_nonneg_left _ (d.density.nonneg _)
  have hh := mass_sum hS m (a.e i)
  have hx := pow_le_pow_left₀ hh.1 hh.2 2
  rwa [mul_pow,sq_abs] at hx

theorem price (hS : 0 < S) (m : ℕ) (d : Frame σ L) (R : Op N) :
    mean σ (a.total mass S m*R) ≤ 8 * rms σ T * rms σ R := by
  have hh : star (a.total mass S m) = a.total mass S m := a.adjoint _
  have he := prepared_inner (A:=a.total mass S m) (B:=R) d.positive
  rw [hh] at he
  exact (abs_le.mp he).2.trans
    (mul_le_mul_of_nonneg_right (a.mass_bound hS m d) prepared_nonneg)

theorem response_bound (hS : 0 < S) {m : ℕ} (hm : ‖T‖ ≤ step S m) (d : Frame σ L) :
    rms σ T^2/2 - S^2 ≤ mean σ (a.total response S m) := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (response_sum hS m ((a.size i).trans hm))
      (d.density.nonneg (a.v i))
  simp only [mul_sub,←mul_div_assoc,Finset.sum_sub_distrib,←Finset.sum_div,
    ←Finset.sum_mul,a.sum_one d,one_mul,←a.second d] at hh
  rw [total,a.mean_eval]
  exact hh

end Spectrum

end Squeezing.WeightedTorque
