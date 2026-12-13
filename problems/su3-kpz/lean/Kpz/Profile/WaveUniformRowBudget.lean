import Kpz.Profile.WaveUniformDiskStep

/-!
# Summing costs by duration

The mesh is chosen after the dimension and the observation
length. With this order of choices the quartic one-site errors
are controlled by a multiple of squared width, uniformly in the
number of lines.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {R : ℝ} {s : ι → RowLabel}
  {L : List ι} {i : ι}

private lemma fourth {r R x : ℝ} (hx : |x| ≤ 2*r*R) :
    x^4 ≤ (2*r*R)^4 := by
  have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at h
  convert pow_le_pow_left₀ (sq_nonneg _) h 2 using 1 <;> ring

lemma variance_cost (hn : 1 < n) (j : Fin n) {r R x : ℝ} (hx : |x| ≤ 2*r*R)
    (ht : 64*r^2*R^2*n*((n:ℝ)+1) ≤ 1) :
    siteVariance x j ≤ 16*R^2/n * (r^2/((n:ℝ)+1)) := by
  have hp : 0 < (n:ℝ) := by positivity
  have h₁ := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (fourth hx)
    (by positivity : 0 ≤ (n:ℝ)*(n+1))
  have h₃ := mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ r^2*R^2)
  refine (siteVariance_le hn j x).trans ?_
  field_simp
  linarith only [h₁,h₂,h₃]

omit [NeZero n] in
lemma frozen_cost {d r R x y h t : ℝ} (hd : 0 < d) (hx : |x| ≤ 2*r*R)
    (hy : |y| ≤ r*R) (he : |x-y| ≤ 12*r*R^2*h)
    (hh : h^2 ≤ t) (ht : r^2*d*(d+1) ≤ t) :
    siteCost d x y (288*R^2*t) ≤ 3000*R^4*t/d * (r^2/(d+1)) := by
  have hp : 0 ≤ t := (sq_nonneg _).trans hh
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) he 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_right (fourth hx) (by positivity : 0 ≤ d*(d+1))
  have h₄ := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ r^2*R^4)
  have h₅ := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ r^2*R^4)
  have h₆ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ R^2*t)
  rw [siteCost]
  field_simp
  linarith only [h₁,h₃,h₄,h₅,h₆,show 0 ≤ r^2*R^4*t by positivity]

omit [NeZero n] [Fintype ι] in
lemma duration_sum_le (n : ℕ) (s : ι → RowLabel) (L : List ι) (f : ι → ℝ) (a : ℝ)
    (h : ∀ i ∈ L, f i ≤ a*((s i).r^2/((n:ℝ)+1))) :
    (L.map f).sum ≤ a * duration n s L := by
  induction L with
  | nil => simp [duration]
  | cons i L ih =>
    change f i + (L.map f).sum ≤ a*((s i).r^2/((n:ℝ)+1) + duration n s L)
    rw [mul_add]
    exact add_le_add (h i (by simp)) (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

variable (hs : ∀ i, Small R (s i)) {w : ℂ}

omit [Fintype ι] in
theorem motion_cost (hr : 0 < R) (hw : ‖w‖ ≤ 1) (L : List ι) :
    moveSum hs w L / n ≤ 288*R^2*duration n s L := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  have hn : 0 < (n:ℝ) := by linarith
  rw [div_le_iff₀ hn,mul_right_comm _ (duration n s L)]
  refine duration_sum_le n s L (fun i => moveSize (params hs w i)) _ (fun i _ => ?_)
  refine (moveSize_bound hr (hs i) hw).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (s i).r),sq_nonneg (s i).r]

omit [Fintype ι] in
theorem variance_sum_le (hr : 0 < R) (hw : ‖w‖ = 1) (hn : 1 < n) (j : Fin n)
    {H : ℝ} (hH : 6*R*H ≤ 1) (L : List ι)
    (h : ∀ i ∈ L, (s i).r ≤ H ∧ |(s i).v| ≤ H ∧
      64*(s i).r^2*R^2*n*((n:ℝ)+1) ≤ 1) :
    logVariance hs w j L ≤ 16*R^2/n * duration n s L :=
  duration_sum_le n s L _ _ fun i hi =>
    variance_cost hn j (argument_near_bound hr (hs i) hw (h i hi).1 (h i hi).2.1 hH) (h i hi).2.2

omit [Fintype ι] in
theorem frozen_sum_le (hr : 0 < R) (hw : ‖w‖ = 1) (n : ℕ) [NeZero n]
    {h t : ℝ} (hH : 6*R*(2*h) ≤ 1) (hh : h^2 ≤ t) (L : List ι)
    (ht : duration n s L = t)
    (hL : ∀ i ∈ L, (s i).r ≤ 2*h ∧ |(s i).v| ≤ 2*h ∧
      (s i).r^2*n*((n:ℝ)+1) ≤ t) :
    pathCost hs w (response R 0 w).re n (288*R^2*t) L ≤ 3000*R^4*t/n*t := by
  refine (duration_sum_le n s L (fun i => siteCost n (params hs w i).re
    ((response R 0 w).re * (s i).r) (288*R^2*t)) (3000*R^4*t/n) ?_).trans_eq (by rw [ht])
  intro i hi
  obtain ⟨h₁,h₂,h₃⟩ := hL i hi
  refine frozen_cost (Nat.cast_pos.mpr (NeZero.pos n))
    (argument_near_bound hr (hs i) hw h₁ h₂ hH) ?_ ?_ hh h₃
  · rw [abs_mul,abs_of_pos (s i).positive,mul_comm _ R]
    exact mul_le_mul_of_nonneg_right (response_zero hr hw) (s i).positive.le
  exact (argument_near_zero hr (hs i) hw h₁ h₂).trans_eq (by ring)

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
