import Gacs.SpatialInformation

/-!
# Information spent by erasures during storage

We reveal an independent branch of a stochastic update. If a branch
consults only the exterior of a block, the loss is at least the
conditional information in that block. The resulting finite-time
inequality permits a different decomposition at each step.
-/

noncomputable section
namespace Gacs.Erasure
open Finset

variable {H X Y W B E : Type*} [Fintype H] [Fintype X] [Fintype Y] [Fintype W]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  {w : H → ℝ} {p : H → X → ℝ}

def branches (u : W → ℝ) (K : W → X → Y → ℝ) (x : X) (y : Y) :=
  ∑ j, u j * K j x y

omit [Fintype H] [Fintype Y] in
theorem after_branches (p : H → X → ℝ) (u : W → ℝ) (K : W → X → Y → ℝ) (i : H) :
    after p (branches u K) i = mix u (fun j => after p (K j) i) := by
  funext y
  simp only [after,branches,mix,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

omit [Fintype Y] in
theorem mix_branches (w : H → ℝ) (p : H → X → ℝ) (u : W → ℝ) (K : W → X → Y → ℝ) :
    mix w (after p (branches u K)) = mix u (fun j => mix w (after p (K j))) := by
  funext y
  rw [mix]
  simp only [after_branches,mix,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem information_branches (h : Ensemble w p)
    {u : W → ℝ} (hu : ∀ j, 0 ≤ u j)
    {K : W → X → Y → ℝ} (hK : ∀ j, Stochastic (K j)) :
    information w (after p (branches u K)) ≤
      ∑ j, u j * information w (after p (K j)) := by
  rw [information,mix_branches]
  have hb (j : W) : Ensemble w (after p (K j)) :=
    ⟨h.positive,h.mass,h.prob.after (hK j)⟩
  calc
    _ ≤ ∑ i, w i * ∑ j, u j * kl (after p (K j) i) (mix w (after p (K j))) := by
      apply sum_le_sum
      intro i _
      rw [after_branches]
      exact mul_le_mul_of_nonneg_left (exposed (fun j => (hb j).row i) hu) (h.positive i).le
    _ = _ := by
      simp only [information,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

omit [Fintype H] [Fintype Y] in
theorem after_observe (p : H → X → ℝ) (g : X → E) (K : E → Y → ℝ) :
    after (observe p g) K = after p (fun x => K (g x)) := by
  funext i y
  exact integral_push (p i) g (fun e => K e y)

/-- The good branches only use the statistic `g`. -/
theorem spent (h : Ensemble w p) (g : X → E)
    {u : W → ℝ} (hu : ∀ j, 0 ≤ u j) (hm : ∑ j, u j = 1)
    {K : W → X → Y → ℝ} (hK : ∀ j, Stochastic (K j)) (S : Finset W)
    (he : ∀ j ∈ S, ∃ G : E → Y → ℝ, Stochastic G ∧ K j = fun x => G (g x))
    {b : ℝ} (hb : b ≤ ∑ j ∈ S, u j) :
    b * (information w p - information w (observe p g)) ≤
      information w p - information w (after p (branches u K)) := by
  let loss := fun j => u j * (information w p - information w (after p (K j)))
  have hd := sub_nonneg.mpr (information_observe h g)
  calc
    _ ≤ (∑ j ∈ S, u j) * (information w p - information w (observe p g)) :=
      mul_le_mul_of_nonneg_right hb hd
    _ ≤ ∑ j ∈ S, loss j := by
      rw [sum_mul]
      refine sum_le_sum fun j hj => ?_
      obtain ⟨G,hG,e⟩ := he j hj
      have hv := information_after (h.observe g) hG
      rw [after_observe,← e] at hv
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hv _) (hu j)
    _ ≤ ∑ j, loss j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
      mul_nonneg (hu j) (sub_nonneg.mpr (information_after h (hK j)))
    _ ≤ _ := by
      simp only [loss,mul_sub,sum_sub_distrib,← sum_mul,hm,one_mul]
      exact sub_le_sub_left (information_branches h hu hK) _

/-- An information cost per step, clipped at zero. -/
theorem spatial_spent (h : Ensemble w p) (f : X → B) (g : X → E)
    {u : W → ℝ} (hu : ∀ j, 0 ≤ u j) (hm : ∑ j, u j = 1)
    {K : W → X → Y → ℝ} (hK : ∀ j, Stochastic (K j)) (S : Finset W)
    (he : ∀ j ∈ S, ∃ G : E → Y → ℝ, Stochastic G ∧ K j = fun x => G (g x))
    {b : ℝ} (hb : b ≤ ∑ j ∈ S, u j) (hn : 0 ≤ b) :
    b * max (information w (observe p f) - spatial (mix w p) f g) 0 ≤
      information w p - information w (after p (branches u K)) := by
  refine le_trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) hn) (spent h g hu hm hK S he hb)
  · linarith [spatial_bound h f g]
  · exact sub_nonneg.mpr (information_observe h g)

/-- Summation permits different regions and branches at every time. -/
theorem budget {b : ℝ} (w : H → ℝ) (p : ℕ → H → X → ℝ)
    (f : ℕ → X → B) (g : ℕ → X → E) (T : ℕ)
    (h : ∀ t ≤ T, Ensemble w (p t))
    (step : ∀ t < T, b * max (information w (observe (p t) (f t)) -
        spatial (mix w (p t)) (f t) (g t)) 0 ≤
        information w (p t) - information w (p (t+1))) :
    b * ∑ t ∈ range T, max (information w (observe (p t) (f t)) -
        spatial (mix w (p t)) (f t) (g t)) 0 ≤ entropy w := by
  rw [mul_sum]
  refine (sum_le_sum (s := range T) fun t ht => step t (mem_range.mp ht)).trans ?_
  rw [sum_range_sub' (fun t => information w (p t))]
  exact (sub_le_self _ (information_nonneg (h T le_rfl))).trans
    (information_le (h 0 (Nat.zero_le T)))

end Gacs.Erasure
