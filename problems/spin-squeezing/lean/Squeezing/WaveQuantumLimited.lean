module

public import Squeezing.WaveQuantumRealization

@[expose] public section

/-!
# Norm estimates on finite subsets of a number space
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {ι : Type*} {u v : Config ι → ℂ} {a b : ℝ}

theorem Limited.mono (h : Limited u a) (ha : 0 ≤ a) (hab : a ≤ b) : Limited u b :=
  fun S => (h S).trans (pow_le_pow_left₀ ha hab 2)

theorem Limited.scale (h : Limited u a) (z : ℂ) : Limited (z • u) (‖z‖*a) := by
  intro S
  simp only [Pi.smul_apply,norm_smul,mul_pow,←mul_sum]
  exact mul_le_mul_of_nonneg_left (h S) (sq_nonneg _)

theorem Limited.neg (h : Limited u a) : Limited (-u) a := by
  intro S
  simpa only [Pi.neg_apply,norm_neg] using h S

theorem Limited.add (h : Limited u a) (h' : Limited v b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Limited (u+v) (a+b) := by
  intro S
  have hh : (∑ m ∈ S, ‖u m‖*‖v m‖) ≤ a*b := by
    rw [←sq_le_sq₀ (by positivity) (mul_nonneg ha hb),mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq S (fun m => ‖u m‖) (fun m => ‖v m‖)).trans
      (mul_le_mul (h S) (h' S) (by positivity) (sq_nonneg _))
  apply le_trans (sum_le_sum (fun m _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u m) (v m)) 2))
  simp only [add_sq, mul_assoc, sum_add_distrib, ←mul_sum]
  exact add_le_add (add_le_add (h S) (mul_le_mul_of_nonneg_left hh (by norm_num))) (h' S)

theorem Limited.sub (h : Limited u a) (h' : Limited v b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Limited (u-v) (a+b) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg ha hb

theorem Limited.dominate (h : Limited u a) (he : ∀ m, ‖v m‖ ≤ ‖u m‖) : Limited v a :=
  fun S => (sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (he m) 2).trans (h S)

/-- A shift with zero matrix element contributes nothing, so it
suffices to check injectivity where the output is nonzero. -/
theorem Limited.shift (h : Limited u a) {f : Config ι → Config ι}
    (hi : Set.InjOn f {m | v m ≠ 0})
    (he : ∀ m, ‖v m‖ ≤ b*‖u (f m)‖) : Limited v (b*a) := by
  classical
  intro S
  let T := S.filter fun m => v m ≠ 0
  have hh : ∑ m ∈ S, ‖v m‖^2 = ∑ m ∈ T, ‖v m‖^2 := by
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro m _
    split
    · rfl
    next hm => simp [not_ne_iff.mp hm]
  rw [hh,mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h (T.image f)) (sq_nonneg b))
  rw [sum_image (s:=T) (fun m hm n hn he => hi (mem_filter.mp hm).2 (mem_filter.mp hn).2 he),
    mul_sum]
  apply sum_le_sum
  intro m _
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (he m) 2

end Squeezing.WaveQuantum
