module

public import Squeezing.WaveQuantumRealization

@[expose] public section

/-!
# Local shifts on the occupation numbers
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open scoped InnerProductSpace ENNReal
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {e : HilbertBasis (Config ι) ℂ E}
variable {A B : Observable ι ℂ} {X Y : E →L[ℂ] E} {K : ℝ}

namespace HP
variable {i j : ι} {α β : ℕ → ℕ} {f g : ℕ → ℝ} {M : ℕ}

def jump (i : ι) (α : ℕ → ℕ) (m : Config ι) : Config ι := by
  classical
  exact Function.update m i (α (m i))

theorem jump_at (i : ι) (α : ℕ → ℕ) (m : Config ι) :
    jump i α m i = α (m i) := by simp [jump]

theorem jump_other (h : i ≠ j) (α : ℕ → ℕ) (m : Config ι) :
    jump i α m j = m j := by simp [jump,h.symm]

theorem jump_id (i : ι) (m : Config ι) : jump i id m = m := by simp [jump]

theorem jump_flip (h : i ≠ j) (α β : ℕ → ℕ) (m : Config ι) :
    jump i α (jump j β m) = jump j β (jump i α m) := by
  classical
  simp only [jump,Function.update_of_ne h,Function.update_of_ne h.symm]
  rw [Function.update_comm h]

theorem lower_raise (i : ι) (m : Config ι) : lower i (raise i m) = m := by
  classical
  simp [lower,raise]

theorem raise_injective (i : ι) : Function.Injective (raise i) :=
  Function.LeftInverse.injective (lower_raise i)

def shift (i : ι) (α : ℕ → ℕ) (f : ℕ → ℝ) : Observable ι ℂ where
  toFun v m := (f (m i):ℂ)*v (jump i α m)
  map_add' u v := by funext m; simp [mul_add]
  map_smul' z v := by funext m; simp [mul_left_comm]

theorem shift_apply (i : ι) (α : ℕ → ℕ) (f : ℕ → ℝ) (v : Config ι → ℂ) (m : Config ι) :
    shift i α f v m = (f (m i):ℂ)*v (jump i α m) := rfl

theorem shift_other (h : i ≠ j) (α β : ℕ → ℕ) (f g : ℕ → ℝ) :
    Commute (shift i α f) (shift j β g) := by
  apply LinearMap.ext
  intro v
  funext m
  rw [mul_apply_eq_comp,mul_apply_eq_comp,shift_apply,shift_apply,shift_apply,shift_apply,
    jump_other h,jump_other h.symm,jump_flip h,mul_left_comm]

theorem sum_shift (i : ι) (α : ℕ → ℕ) (f : ℕ → ℝ)
    (v : Config ι → ℂ)
    (S : Finset (Config ι)) :
    ∑ m ∈ S, ‖shift i α f v m‖^2 =
      ∑ m ∈ S with f (m i) ≠ 0, (f (m i))^2 * ‖v (jump i α m)‖^2 := by
  rw [sum_filter]
  apply sum_congr rfl
  intro m _
  rw [shift_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  split
  · rfl
  next h => simp [not_ne_iff.mp h]

theorem shift_bound (i : ι) (α : ℕ → ℕ) (f : ℕ → ℝ)
    (hi : Set.InjOn (jump i α) {m | f (m i) ≠ 0}) (hk : 0 ≤ K) (hf : ∀ n, |f n| ≤ K)
    (e : HilbertBasis (Config ι) ℂ E) (u : E) :
    Limited (shift i α f (coeff e u)) (K*‖u‖) := by
  classical
  intro S
  rw [sum_shift i α f,mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (coeff_limited e u ((S.filter fun m => f (m i) ≠ 0).image (jump i α))) (sq_nonneg K))
  rw [sum_image (s:=S.filter fun m => f (m i) ≠ 0) (fun m hm n hn h => hi (mem_filter.mp hm).2 (mem_filter.mp hn).2 h),mul_sum]
  apply sum_le_sum
  intro m _
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hk).mpr (hf (m i)) |>
    fun h => by rwa [sq_abs] at h) (sq_nonneg _)

theorem shift_realize (i : ι) (α : ℕ → ℕ) (f : ℕ → ℝ)
    (hi : Set.InjOn (jump i α) {m | f (m i) ≠ 0}) (hk : 0 ≤ K) (hf : ∀ n, |f n| ≤ K)
    (e : HilbertBasis (Config ι) ℂ E) :
    ∃ X, Realizes e (shift i α f) X ∧ ‖X‖ ≤ K :=
  realize _ _ hk (shift_bound i α f hi hk hf e)

theorem fixed_inj (i : ι) (f : ℕ → ℝ) : Set.InjOn (jump i id) {m | f (m i) ≠ 0} := by
  intro m _ n _ h
  rwa [jump_id,jump_id] at h

theorem lower_inj (i : ι) (hf : f 0 = 0) :
    Set.InjOn (jump i (fun n => n-1)) {m | f (m i) ≠ 0} := by
  intro m hm n hn h
  have hp (k : ℕ) (hk : f k ≠ 0) : 0 < k := Nat.pos_of_ne_zero (fun he => hk (he ▸ hf))
  exact (raise_lower _ _ (hp _ hm)).symm.trans
    ((congrArg (raise i) h).trans (raise_lower _ _ (hp _ hn)))

end HP
end Spin
end Squeezing.WaveQuantum
