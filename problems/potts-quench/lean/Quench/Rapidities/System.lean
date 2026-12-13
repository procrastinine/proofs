module

public import Quench.Rapidities.Angle
public import Quench.Rapidities.Staircase

/-!
# Ordered solutions on the critical parameter rectangle
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

def region : Set (ℝ × ℝ) :=
  Set.Icc 0 (π/2) ×ˢ Set.Ioo (-(1/2)) (1/2)

def ray (γ : ℝ) (u : Fin n → ℝ) := counting (phaseAngle γ (1/2)) (phaseAngle γ 1) u

def equations (n : ℕ) (w : (ℝ × ℝ) × (Fin n → ℝ)) (j : Fin n) :=
  ray w.1.1 w.2 (w.2 j) - quantum j - w.1.2

structure Good (p : ℝ × ℝ) (u : Fin n → ℝ) : Prop where
  ordered : StrictMono u
  root : ∀ j, ray p.1 u (u j) = quantum j + p.2
  bound : ∀ x, |deviation u (ray p.1 u) p.2 x| ≤ 1/2

/-- Select the good solution when it exists. The equations and the
staircase bound will determine this function uniquely on `region`. -/
def roots (n : ℕ) (p : ℝ × ℝ) : Fin n → ℝ := by
  classical
  exact if h : ∃ u : Fin n → ℝ, Good p u then h.choose else 0

variable {γ : ℝ} {p : ℝ × ℝ}

theorem region_twist (h : p ∈ region) : |p.2| < 1/2 := abs_lt.mpr h.2

theorem region_gamma (h : p ∈ region) : p.1 ∈ Set.Icc 0 (π/2) := h.1

theorem equations_zero :
    equations n (p,u) = 0 ↔ ∀ j, ray p.1 u (u j) = quantum j + p.2 := by
  rw [funext_iff]
  simp only [equations,Pi.zero_apply,sub_eq_iff_eq_add',add_zero]

theorem Good.zero (h : Good p u) : equations n (p,u) = 0 := equations_zero.mpr h.root

theorem Good.bounded (h : Good p u) (hp : p ∈ region) (x : ℝ) :
    |ray p.1 u x| ≤ 1+(n:ℝ)/2 := by
  have hc := (region_twist hp).le
  have ht := h.bound x
  unfold deviation discrepancy at ht
  have he := abs_sub_le (ray p.1 u x) (count u x) 0
  have hf := abs_sub_le (ray p.1 u x - count u x) p.2 0
  rw [sub_zero,sub_zero] at he hf
  linarith [count_bound u x]

theorem ray_deriv (hg : γ ∈ Set.Icc 0 (π/2)) (u : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (ray γ u)
      (2*(n:ℝ)*phaseDensity γ (1/2) x - ∑ j, phaseDensity γ 1 (x-u j)) x :=
  counting_deriv (phaseAngle_deriv hg.1 (by norm_num) (by linarith [hg.2,pi_pos]))
    (phaseAngle_deriv hg.1 one_pos (by linarith [hg.2])) u x

theorem ray_diff (hg : γ ∈ Set.Icc 0 (π/2)) (u : Fin n → ℝ) : Differentiable ℝ (ray γ u) :=
  fun x => (ray_deriv hg u x).differentiableAt

theorem ray_top (hg : γ ∈ Set.Icc 0 (π/2)) (u : Fin n → ℝ) :
    Tendsto (ray γ u) atTop (𝓝 ((n:ℝ)/2)) := by
  have h₀ := phaseAngle_top hg.1 (show (0:ℝ) < 1/2 by norm_num) (by linarith [hg.2,pi_pos])
  have h₁ := phaseAngle_top hg.1 one_pos (by linarith [hg.2])
  have he (j : Fin n) : Tendsto (fun x => x-u j) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ tendsto_id
  have ht := (h₀.const_mul (2*(n:ℝ))).sub
    (tendsto_finsetSum Finset.univ fun j _ => h₁.comp (he j))
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  convert ht using 2
  · rfl
  ring

theorem ray_bot (hg : γ ∈ Set.Icc 0 (π/2)) (u : Fin n → ℝ) :
    Tendsto (ray γ u) atBot (𝓝 (-(n:ℝ)/2)) := by
  have ht := ((ray_top hg (-u)).comp tendsto_neg_atBot_atTop).neg
  rw [← neg_div] at ht
  refine ht.congr fun x => ?_
  have he (j : Fin n) : -x - (-u) j = -(x-u j) := by rw [Pi.neg_apply];ring
  simp only [Function.comp_apply,ray,counting,he,phaseAngle_odd _ _ _,sum_neg_distrib]
  ring

end Quench.Bethe
end
