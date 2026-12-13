module

public import Quench.FK.WireBound

/-!
# Controlling bounded observables of two cluster partitions

For any real observable whose changes are dominated by those of an
increasing function, adding or subtracting it preserves monotonicity.
Positive association therefore bounds absolute covariances. Applying
this argument to the numbers of connected pairs bounds arbitrary
partition covariances by a sum of cross-connections.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

variable {V E I J : Type*}

namespace Model

variable (P : Model V E) (r : Setoid V) (T : Finset E)

theorem mean_sum [Fintype I] (f : I → Finset E → ℝ) :
    P.mean r T (fun ω => ∑ i, f i ω) = ∑ i, P.mean r T (f i) := by
  simp only [mean, total, mul_sum, div_eq_mul_inv, sum_mul]
  rw [sum_comm]

theorem cov_sum [Fintype I] (f : I → Finset E → ℝ) (g : Finset E → ℝ) :
    P.cov r T (fun ω => ∑ i, f i ω) g = ∑ i, P.cov r T (f i) g := by
  simp only [cov, sum_mul, P.mean_sum, sum_sub_distrib]

theorem cov_sum_right [Fintype I] (f : Finset E → ℝ) (g : I → Finset E → ℝ) :
    P.cov r T f (fun ω => ∑ i, g i ω) = ∑ i, P.cov r T f (g i) := by
  simp only [cov, mul_sum, P.mean_sum, sum_sub_distrib]

theorem cov_add (f g h : Finset E → ℝ) :
    P.cov r T (fun ω => f ω + g ω) h = P.cov r T f h + P.cov r T g h := by
  simp only [cov, add_mul, mean_add]
  ring

theorem cov_sub (f g h : Finset E → ℝ) :
    P.cov r T (fun ω => f ω - g ω) h = P.cov r T f h - P.cov r T g h := by
  simp only [cov, sub_mul, mean_sub]
  ring

theorem cov_add_right (f g h : Finset E → ℝ) :
    P.cov r T h (fun ω => f ω + g ω) = P.cov r T h f + P.cov r T h g := by
  simp only [cov, mul_add, mean_add]
  ring

theorem cov_sub_right (f g h : Finset E → ℝ) :
    P.cov r T h (fun ω => f ω - g ω) = P.cov r T h f - P.cov r T h g := by
  simp only [cov, mul_sub, mean_sub]
  ring

theorem cov_scaled (a b : ℝ) (f g : Finset E → ℝ) :
    P.cov r T (fun ω => a * f ω) (fun ω => b * g ω) = a * b * P.cov r T f g := by
  unfold cov
  simp only [show (fun ω => a * f ω * (b * g ω)) =
    (fun ω => a * b * (f ω * g ω)) by funext ω; ring, mean_mul]
  ring

theorem cov_comparison [Finite V] [DecidableEq E]
    {F G f g : Finset E → ℝ}
    (hf : ∀ ω ξ, ω ⊆ ξ → |f ξ - f ω| ≤ F ξ - F ω)
    (hg : ∀ ω ξ, ω ⊆ ξ → |g ξ - g ω| ≤ G ξ - G ω) :
    |P.cov r T f g| ≤ P.cov r T F G := by
  have hf₁ : Monotone (fun ω => F ω + f ω) := by
    intro ω ξ h
    linarith [(abs_le.mp (hf ω ξ h)).1]
  have hf₂ : Monotone (fun ω => F ω - f ω) := by
    intro ω ξ h
    linarith [(abs_le.mp (hf ω ξ h)).2]
  have hg₁ : Monotone (fun ω => G ω + g ω) := by
    intro ω ξ h
    linarith [(abs_le.mp (hg ω ξ h)).1]
  have hg₂ : Monotone (fun ω => G ω - g ω) := by
    intro ω ξ h
    linarith [(abs_le.mp (hg ω ξ h)).2]
  have a := P.cov_nonneg T r hf₁ hg₁
  have b := P.cov_nonneg T r hf₂ hg₂
  have c := P.cov_nonneg T r hf₂ hg₁
  have d := P.cov_nonneg T r hf₁ hg₂
  simp only [cov_add, cov_sub, cov_add_right, cov_sub_right] at a b c d
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [Fintype I] [Fintype J] (x : I → V) (y : J → V)

/-- Number of ordered pairs on the two lists in a common component. -/
def reach (ω : Finset E) := ∑ i, ∑ j, P.connect r (x i,y j) ω

theorem reach_nonneg (ω : Finset E) : 0 ≤ P.reach r x y ω :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => (linked_mem _ _).1

theorem reach_mono : Monotone (P.reach r x y) :=
  fun _ _ h => sum_le_sum fun _ _ => sum_le_sum fun _ _ => P.connect_mono _ _ h

theorem reach_one (ω : Finset E) (i : I) (j : J)
    (h : (r ⊔ links P.ends ω) (x i) (y j)) :
    1 ≤ P.reach r x y ω := by
  rw [show (1:ℝ) = P.connect r (x i,y j) ω by simp [connect, linked, h]]
  refine (single_le_sum (s := univ) (f := fun j => P.connect r (x i,y j) ω)
    (fun _ _ => (linked_mem _ _).1) (mem_univ j)).trans ?_
  exact single_le_sum (f := fun i => ∑ j, P.connect r (x i,y j) ω)
    (fun _ _ => sum_nonneg fun _ _ => (linked_mem _ _).1) (mem_univ i)

theorem mean_reach :
    P.mean r T (P.reach r x y) = ∑ i, ∑ j, P.prob r T (x i,y j) := by
  unfold reach
  simp only [prob, mean_sum]

theorem cov_reach [Finite V] [DecidableEq E] (hq : 2 ≤ P.q) :
    P.cov r T (P.reach r x x) (P.reach r y y) ≤
      2 * Fintype.card I * Fintype.card J * P.mean r T (P.reach r x y) := by
  rw [mean_reach]
  unfold reach
  simp only [cov_sum]
  simp only [cov_sum_right]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
    sum_le_sum fun l _ => P.connectivity_cov r T hq (x i,x j) (y k,y l)).trans_eq ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  ring

end Model

end Quench.FK
