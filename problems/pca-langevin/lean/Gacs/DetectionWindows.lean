import Gacs.DetectionHazard

/-!
# Exponential waiting bound with insertions

Compose prescribed contractions or reads with intervals of continuous
evolution. Only the forward equation for sector masses is needed. Clock
outcomes are allowed to depend on time and on the current sector.
-/

noncomputable section

open Finset

namespace Gacs.Detection

variable {X C : Type*} [Fintype X] [Fintype C] [DecidableEq C]

theorem continuous_window {s t γ : ℝ} (hst : s ≤ t) (hγ : 0 ≤ γ)
    (d : X → ℕ) (p : X → Finset C) (m : ℝ → X → ℝ)
    (hc : ∀ x, ContinuousOn (fun u => m u x) (Set.Icc s t))
    (o : ∀ u, Rings d p (m u))
    (eqn : ∀ u ∈ Set.Ioo s t, ∀ x,
      HasDerivAt (fun z => m z x) (rate d p (m u) (o u) γ x) u) :
    total d (m t) ≤ total d (m s) := by
  have he : AntitoneOn (fun u => total d (m u)) (Set.Icc s t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t)
      (f' := fun u => total d (rate d p (m u) (o u) γ))
    · exact continuousOn_finsetSum _ fun x _ => continuousOn_const.mul (hc x)
    · intro u hu
      rw [interior_Icc] at hu
      exact (HasDerivAt.fun_sum (u := univ) fun x _ =>
        (eqn u hu x).const_mul (discount (d x))).hasDerivWithinAt
    · exact fun u _ => drift _ _ _ _ hγ
  exact he ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩ hst

inductive Run (C : Type*) [Fintype C] [DecidableEq C] (d : X → ℕ) (γ : ℝ) :
    (X → ℝ) → (X → ℝ) → Prop where
  | empty (v : X → ℝ) : Run C d γ v v
  | event {v : X → ℝ} {hit : X → Prop} (o : Outcome d hit v) : Run C d γ v o.out
  | wait {s t : ℝ} (hst : s ≤ t) (p : X → Finset C) (m : ℝ → X → ℝ)
      (hc : ∀ x, ContinuousOn (fun u => m u x) (Set.Icc s t))
      (o : ∀ u, Rings d p (m u))
      (eqn : ∀ u ∈ Set.Ioo s t, ∀ x,
        HasDerivAt (fun z => m z x) (rate d p (m u) (o u) γ x) u) :
      Run C d γ (m s) (m t)
  | append {u v w : X → ℝ} : Run C d γ u v → Run C d γ v w → Run C d γ u w

namespace Run

variable {d : X → ℕ} {γ : ℝ} {v w : X → ℝ}

theorem contracts (run : Run C d γ v w) (hγ : 0 ≤ γ) : total d w ≤ total d v := by
  induction run with
  | empty => exact le_rfl
  | event o => exact o.nonincrease
  | wait hst p m hc o eqn => exact continuous_window hst hγ d p m hc o eqn
  | append _ _ h₁ h₂ => exact h₂.trans h₁

theorem waiting (run : Run C d γ v w) (hγ : 0 ≤ γ)
    (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 ≤ w x) (budget : ∑ x, v x ≤ 1)
    (k : ℕ) (hk : ∀ x, d x ≤ k) :
    ∑ x, w x ≤ (2:ℝ)^k := by
  have hu : total d v ≤ ∑ x, v x := by
    unfold total
    apply sum_le_sum
    intro x _
    have he : discount (d x) ≤ 1 := by
      simpa [discount] using (discount_le (Nat.zero_le (d x)))
    exact mul_le_of_le_one_left (hv x) he
  have hl : discount k * ∑ x, w x ≤ total d w := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (discount_le (hk x)) (hw x)
  have he := hl.trans ((run.contracts hγ).trans (hu.trans budget))
  unfold discount at he
  rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one] at he
  exact he

end Run
end Gacs.Detection
