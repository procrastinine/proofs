module

public import Squeezing.QuarticThermalSpectatorCell

@[expose] public section

/-!
# Arbitrarily high polynomial accuracy with fixed interaction order

Fix the desired exponent $k$. The power $2k+2$ of the spectator
Casimir is a polynomial in two-body terms. At the two separately matched
temperatures the expectation of every observable differs by at most a
constant times its norm divided by $n^k$, where $n$ counts the groups
of 256 spins.
-/

noncomputable section
namespace Squeezing.QuarticThermal.Spectator.Cell

open ChainOperators HybridCasimir HybridQuench HybridGibbs Conjecture
open Axial GuardHilbert

variable {n : ℕ}

def power (k : ℕ) := 2*k+2

def cost (k : ℕ) := 257*Real.exp 1*Levels.momentConstant (power k)

def susceptibility (k : ℕ) := 35 + 2048*cost k

def accuracy (k : ℕ) :=
  Real.sqrt (2*(32*cost k)^2 + 256*(32*(2*(1/32)+1)+1)*256*cost k)

theorem cost_pos (k : ℕ) : 0 < cost k :=
  mul_pos (by positivity) (Levels.momentConstant_pos _)

theorem signal_cost (hn : 0 < n) (k : ℕ) (β : ℝ) :
    transferCost (sites n) *
        gibbs (base (l n) (r n) (w n)) (signal (255*n) n (power k)) β ≤
      cost k / (n:ℝ)^(2*k+1) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp' : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply (mul_le_mul_of_nonneg_left
    (signal_gibbs hn (start n) (finish n) (bond n) (power k) β)
    (QuarticThermal.cost_pos (sites n)).le).trans
  have h₁ : transferCost (sites n) ≤ 257*n*Real.exp 1 := by
    unfold transferCost
    rw [count]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  apply (mul_le_mul_of_nonneg_right h₁
    (div_nonneg (Levels.momentConstant_pos _).le (by positivity))).trans_eq
  unfold cost power
  rw [pow_succ (n:ℝ) (2*k+1)]
  field_simp

theorem axial_linear (hn : 0 < n) (k : ℕ) {β : ℝ} (hβ : 1/68 ≤ β) :
    (sites n:ℝ)/(2*β) + 1/4 + 8*(sites n:ℝ)^2 * (cost k/(n:ℝ)^(2*k+1)) ≤
      susceptibility k * sites n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (sites n:ℝ)/(2*β) ≤ 34*(sites n:ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (show (0:ℝ) < 2*(1/68) by norm_num)
      (mul_le_mul_of_nonneg_left hβ (by norm_num))).trans_eq (by ring)
  have h₂ : 8*(sites n:ℝ)^2 * (cost k/(n:ℝ)^(2*k+1)) ≤ 2048*cost k*sites n := by
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (cost_pos k).le hp
      (le_self_pow₀ hp' (by omega : 2*k+1 ≠ 0))) (by positivity)).trans_eq
    rw [count]
    field_simp
    ring
  unfold susceptibility
  have h₃ : (256:ℝ) ≤ sites n := by exact_mod_cast count_le hn
  linarith only [h₁,h₂,h₃]

theorem error_rate (hn : 0 < n) (k : ℕ) :
    adjustedError (sites n) (1/32) (cost k/(n:ℝ)^(2*k+1)) ≤
      (accuracy k/(n:ℝ)^k)^2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc := cost_pos k
  unfold adjustedError accuracy
  rw [count,div_pow,Real.sq_sqrt (by positivity),add_div]
  apply add_le_add
  · have h : 32*(cost k/(n:ℝ)^(2*k+1)) ≤ 32*(cost k/(n:ℝ)^k) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hc.le (by positivity)
        (pow_le_pow_right₀ hp' (by omega))) (by norm_num)
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    ring
  · apply le_of_eq
    rw [pow_succ,show 2*k = k*2 by omega,pow_mul]
    field_simp

theorem pair (hn : 0 < n) (k : ℕ) :
    let N := sites n
    let H := Hamiltonian n (power k)
    let G := reference n
    ∃ β ∈ Set.Icc (1/68:ℝ) 64, ∃ γ ∈ Set.Icc (1/68:ℝ) 64,
      gibbs H H β = expval H (plusX N) ∧ gibbs G G γ = expval G (plusX N) ∧
      expval H (plusX N) = expval G (plusX N) ∧
      (N:ℝ)^2/8 ≤ gibbs H (planar N) β ∧ (N:ℝ)^2/8 ≤ gibbs G (planar N) γ ∧
      gibbs H ((jz N)^2) β ≤ susceptibility k * N ∧
      gibbs G ((jz N)^2) γ ≤ (N:ℝ)/(2*γ)+1/4 ∧
      ∀ A : Op N, |gibbs H A β - gibbs G A γ| ≤ ‖A‖*(accuracy k/(n:ℝ)^k) := by
  obtain ⟨β,hβ,γ,hγ,he,hf,hs,hp,hq,hz,hw,ha⟩ :=
    adjusted_pair (count_le hn) (by norm_num : (0:ℝ) ≤ 1/32)
      (absolute hn) (mass hn) (favorable n) (admissible hn (power k))
      (fun β _ => signal_cost hn k β)
  rw [show Polarized.hot (1/32) = 1/68 by norm_num [Polarized.hot]] at hβ hγ
  refine ⟨β,hβ,γ,hγ,he,hf,hs,hp,hq,hz.trans (axial_linear hn k hβ.1),hw,?_⟩
  intro A
  apply abs_le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _)
    (div_nonneg (Real.sqrt_nonneg _) (by positivity)))
  rw [mul_pow]
  exact (ha A).trans (mul_le_mul_of_nonneg_left (error_rate hn k) (sq_nonneg _))

end Squeezing.QuarticThermal.Spectator.Cell
