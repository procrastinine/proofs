import Gacs.DetectionIntegral

/-!
# Summing orders of the amplitude expansion

Each coordinate records either one insertion (`none`) or `j+2` insertions.
Counts at repeated insertions are bounded by the total number of labels
they can change. The single-insertion estimate has no size factor.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace Gacs.Detection

def repeated (k T h : ℝ) (j : ℕ) :=
  √(((j:ℝ)+2)*k) * (T*h)^(j+2) / (j+2).factorial

theorem repeat_bound {k T h : ℝ} (_hk : 0 ≤ k) (ht : 0 ≤ T) (hh : 0 ≤ h) (hu : h ≤ 1)
    (j : ℕ) :
    repeated k T h j ≤ √k * h^2 * T^2 * (T^j / j.factorial) := by
  have h₁ : √((j:ℝ)+2) ≤ ((j:ℝ)+2)*((j:ℝ)+1) := by
    have hs := sq_sqrt (by positivity : 0 ≤ (j:ℝ)+2)
    nlinarith [sq_nonneg (√((j:ℝ)+2)-1), Nat.cast_nonneg (α := ℝ) j]
  have h₂ : h^(j+2) ≤ h^2 := pow_le_pow_of_le_one hh hu (by omega)
  unfold repeated
  rw [sqrt_mul (by positivity), mul_pow, Nat.factorial_succ, Nat.factorial_succ]
  calc
    _ ≤ (((j:ℝ)+2)*((j:ℝ)+1)) * √k * (T^(j+2) * h^2) /
        ↑((j+1+1) * ((j+1) * j.factorial)) := by gcongr
    _ = _ := by
      push_cast
      have hj : 0 < (j.factorial:ℝ) := by positivity
      rw [pow_add, show (j:ℝ)+1+1 = j+2 by ring]
      field_simp

def cost {m : ℕ} (k T γ h : ℝ) : Option (Fin m) → ℝ
  | none => √(4*T/γ)*h
  | some j => repeated k T h j

theorem sum_cost {m : ℕ} {k T h : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ T) (hh : 0 ≤ h) (hu : h ≤ 1)
    (γ : ℝ) :
    (∑ j : Option (Fin m), cost k T γ h j) ≤
      √(4*T/γ)*h + √k * h^2 * T^2 * exp T := by
  rw [Fintype.sum_option]
  refine add_le_add le_rfl ?_
  change (∑ j : Fin m, repeated k T h j.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range (repeated k T h)]
  refine le_trans (sum_le_sum (fun j _ => repeat_bound hk ht hh hu j)) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg ht _) (by positivity)

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]

theorem expansion (T γ : ℝ) (k h : I → ℝ) (hk : ∀ i, 0 ≤ k i) (ht : 0 ≤ T)
    (hh : ∀ i, 0 ≤ h i) (hu : ∀ i, h i ≤ 1)
    (v : (m : ℕ) → (I → Option (Fin m)) → E)
    (hv : ∀ m j, ‖v m j‖ ≤ ∏ i, cost (k i) T γ (h i) (j i))
    (z : E) (hz : Tendsto (fun m => ∑ j, v m j) atTop (𝓝 z)) :
    ‖z‖^2 ≤ ∏ i, (√(4*T/γ)*h i + √(k i) * (h i)^2 * T^2 * exp T)^2 := by
  have hn {m : ℕ} (i : I) (j : Option (Fin m)) : 0 ≤ cost (k i) T γ (h i) j := by
    have := hh i
    cases j <;> simp only [cost, repeated] <;> positivity
  rw [prod_pow]
  refine pow_le_pow_left₀ (norm_nonneg z) (le_of_tendsto hz.norm (Eventually.of_forall ?_)) 2
  intro m
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => hv m j)).trans ?_)
  rw [← Fintype.prod_sum (fun i (j : Option (Fin m)) => cost (k i) T γ (h i) j)]
  exact Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => hn i j)
    (fun i _ => sum_cost (hk i) ht (hh i) (hu i) γ)

end Gacs.Detection
