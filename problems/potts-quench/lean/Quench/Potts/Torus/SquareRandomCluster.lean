module

public import Quench.Potts.Torus.SquareGrid

/-!
# The unnormalized two-spin trace and the periodic random-cluster law

At the self-dual coupling all four factors at an odd vertex give the
same odds. This gives exact cluster probabilities at even vertices,
with normalization by the unmarked trace of the original matrix.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Matrix FK

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n m : ℕ} [NeZero n] [NeZero m] {r : ℝ}

omit [DecidableEq C] [Nonempty C] [NeZero n] [NeZero m] in
theorem dual (hq : q C * r^2 = 1) (hr : 0 < r) :
    r * Real.sqrt (q C) = 1 ∧ q C * r = Real.sqrt (q C) := by
  have hq' : 0 ≤ q C := Nat.cast_nonneg _
  have he : (r * Real.sqrt (q C))^2 = 1 := by
    rw [mul_pow, Real.sq_sqrt hq', mul_comm, hq]
  have ho : r * Real.sqrt (q C) = 1 :=
    (sq_eq_one_iff.mp he).resolve_right (by
      have h := mul_nonneg hr.le (Real.sqrt_nonneg (q C))
      linarith)
  refine ⟨ho,mul_right_cancel₀ hr.ne' ?_⟩
  rw [mul_assoc, ← sq, hq, mul_comm, ho]

def unmarked (C : Type*) [Fintype C] [DecidableEq C] (a r : ℝ) (n m : ℕ) :=
  trace (transfer C n a r ^ m)

def prob (C : Type*) [Fintype C] [Nonempty C] (v : Vertex m n) :=
  ((grid m n).model C).prob ⊥ univ (even 0 0, v)

omit [Nonempty C] [NeZero n] in
theorem unmarked_eq (C : Type*) [Fintype C] [DecidableEq C] (a r : ℝ) :
    unmarked C a r n m = ∑ x : Array m n C, weight a r x :=
  trace_power_paths (NeZero.pos _) _

theorem sum_grid (a : ℝ) (hq : q C * r^2 = 1) (hr : 0 < r) (F : Array m n C → ℝ) :
    (∑ x, weight a r x * F x) = ((a^2*r)^2)^(m*n) *
      ∑ s, ((grid m n).model C).spinWeight univ s * F (fun i j => s (even i j)) := by
  rw [← Equiv.sum_comp (fill m n C), Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [eliminate_odd a (dual hq hr).1 (dual hq hr).2, mul_assoc, Finset.sum_mul]
  simp only [fill_even,grid_weight]

theorem trace_grid (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (a : ℝ) (hq : q C * r^2 = 1) (hr : 0 < r) :
    unmarked C a r n m = ((a^2*r)^2)^(m*n) * ((grid m n).model C).Z ⊥ univ := by
  rw [unmarked_eq]
  have h := sum_grid a hq hr (fun _ : Array m n C => 1)
  have he := ((grid m n).model C).spin_partition ⊥ univ rfl (C := C)
  rw [Model.spinTotal, colour_eq_bot] at he
  rw [he] at h
  simpa using h

theorem unmarked_pos (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    {a : ℝ} (ha : 0 < a) (hq : q C * r^2 = 1) (hr : 0 < r) :
    0 < unmarked C a r n m := by
  rw [trace_grid C a hq hr]
  exact mul_pos (by positivity) (((grid m n).model C).Z_pos _ _)

theorem point_probability (a : ℝ) (hq : q C * r^2 = 1) (hr : 0 < r)
    {f : C → ℝ} (hf : ∑ c, f c = 0) (i : Fin m) (j : Fin n) :
    point a r f i j = unmarked C a r n m * spinVariance f * prob C (even i j) := by
  rw [point_sum]
  simp only [mul_assoc]
  rw [sum_grid a hq hr (fun x => f (x 0 0) * f (x i j)), trace_grid C a hq hr,
    Model.spin_total_free _ _ rfl, Model.spin_pair _ _ _ rfl _ _ _ _ hf]
  simp only [spinVariance,prob,mul_assoc]

theorem point_nonneg (a : ℝ) (hq : q C * r^2 = 1) (hr : 0 < r)
    {f : C → ℝ} (hf : ∑ c, f c = 0) (i : Fin m) (j : Fin n) :
    0 ≤ point a r f i j := by
  rw [point_probability a hq hr hf, unmarked_eq]
  exact mul_nonneg (mul_nonneg (sum_nonneg fun x _ => weight_nonneg a hq hr x)
    (div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)))
    (((grid m n).model C).prob_mem ⊥ univ _).1

theorem susceptibility_prob (a : ℝ) (hq : q C * r^2 = 1) (hr : 0 < r)
    {f : C → ℝ} (hf : ∑ c, f c = 0) :
    susceptibility a r f n m = unmarked C a r n m * spinVariance f *
      ((∑ i : Fin m, ∑ j : Fin n, prob C (even i j)) / (m*n : ℝ)) := by
  simp only [susceptibility, Heat.intervalMean, point_probability a hq hr hf, ← Finset.mul_sum]
  rw [div_eq_mul_inv, mul_inv]
  ring

end Quench.Potts.SpinTorus
