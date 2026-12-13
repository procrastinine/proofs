module

public import Squeezing.GraphDynamicsScale

@[expose] public section

/-!
# The Casimir as a function of the spin deficit
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open scoped InnerProductSpace

variable {N l k : ℕ}


open GraphEnergy CollectiveTraces

def eigen (N l : ℕ) : ℝ := (l:ℝ) * ((N:ℝ)+1-l)/N

theorem deficit_spectral (N : ℕ) : deficit N = weight N (eigen N) := by
  apply ContinuousLinearMap.ext
  intro v
  apply P_ext
  intro l
  rw [P_weight,deficit,sub_apply,smul_apply,one_apply_eq_self,smul_apply,map_sub,
    map_smul,map_smul,←mul_apply_eq_comp,P_casimir,smul_apply,smul_smul,←sub_smul,
    ←Complex.ofReal_mul,←Complex.ofReal_sub]
  congr 2
  rw [eigen,value,spin]
  ring

theorem eigen_le (hn : 0 < N) (l : ℕ) : eigen N l ≤ l := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [eigen,div_le_iff₀ hN]
  by_cases hl : l = 0
  · simp [hl]
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
  nlinarith

theorem deficit_le (hn : 0 < N) (v : Space N) : expval (deficit N) v ≤ expval (loss N) v := by
  rw [deficit_spectral,loss,form_weight,form_weight,moment,moment]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (eigen_le hn i) (sq_nonneg _)

theorem eigen_lower (hn : 0 < N) {θ : ℝ} (hl : (l:ℝ) ≤ θ*N) :
    (1-θ)*l ≤ eigen N l := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [eigen,le_div_iff₀ hN]
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg l),Nat.cast_nonneg (α:=ℝ) l]

theorem deficit_lower (hn : 0 < N) {θ : ℝ} (hθ : 0 ≤ θ) {v : Space N}
    (hv : Below ⌊θ*N⌋₊ v) : (1-θ)*expval (loss N) v ≤ expval (deficit N) v := by
  rw [deficit_spectral,loss,form_weight,form_weight,moment,moment,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  by_cases hl : ⌊θ*N⌋₊ < l
  · simp [hv l hl]
  have hc : (l:ℝ) ≤ ⌊θ*N⌋₊ := by exact_mod_cast (not_lt.mp hl)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (eigen_lower hn
    (hc.trans (Nat.floor_le (mul_nonneg hθ (Nat.cast_nonneg _))))) (sq_nonneg _)

theorem deficit_half (hn : 0 < N) (v : Space N) :
    expval (loss N) v / 2 ≤ expval (deficit N) v := by
  have hv : Below ⌊(1/2:ℝ)*N⌋₊ v := by
    intro l hl
    have hl' : 1/2*(N:ℝ) < l := Nat.lt_of_floor_lt hl
    have hh : N < 2*l := by exact_mod_cast (show (N:ℝ) < 2*l by linarith)
    rw [P_zero hh]
    rfl
  linarith only [deficit_lower hn (by norm_num : (0:ℝ) ≤ 1/2) hv]

theorem deficit_pos (hn : 0 < N) (v : Space N) : 0 ≤ expval (deficit N) v :=
  (div_nonneg (form_loss_nonneg v) (by norm_num)).trans (deficit_half hn v)

theorem deficit_rotational (N : ℕ) : Rotational (deficit N) :=
  ⟨by rw [deficit_spectral]; exact weight_symm _ _,
    (deficit_commute (spin_invariant N).1).symm,
    (deficit_commute (spin_invariant N).2.1).symm,
    (deficit_commute (spin_invariant N).2.2).symm⟩

theorem loss_commute {Z : Op N} (h : Commute (casimir N) Z) : Commute (loss N) Z :=
  weight_commute _ h

end Squeezing.GraphDynamics
