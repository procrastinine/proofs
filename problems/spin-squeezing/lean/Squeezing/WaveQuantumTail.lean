module

public import Squeezing.WaveQuantumMass

@[expose] public section

/-!
# High creation moments suppress large occupations
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {ψ : ℕ → E} {r n m l q : ℕ} {R D c d : ℝ}

variable {k j : ℕ} {Y : ℝ}

theorem creation_step (k i : ℕ) (v : ℕ → E) :
    (up^(k+1) : Mode E) v (i+(k+1)) =
      (Real.sqrt (i+k+1):ℂ) • (up^k : Mode E) v (i+k) := by
  rw [pow_succ',mul_apply_eq_comp,up_apply,←add_assoc,Nat.add_sub_cancel]
  push_cast
  rfl

theorem creation_weight (k i : ℕ) (v : ℕ → E) :
    (i+1:ℝ)^k*‖v i‖^2 ≤ ‖(up^k : Mode E) v (i+k)‖^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [creation_step,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
      Real.sq_sqrt (by positivity),pow_succ' _ k,mul_assoc]
    exact mul_le_mul (by linarith only [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) ih
      (by positivity) (by positivity)

theorem creation_moment (k l : ℕ) (v : ℕ → E) :
    ∑ i ∈ range l, (i+1:ℝ)^k*‖v i‖^2 ≤ mass (l+k) ((up^k : Mode E) v)^2 := by
  apply (sum_le_sum (fun (i : ℕ) _ => creation_weight k i v)).trans
  rw [mass_sq,←sum_image (f:=fun i => ‖(up^k : Mode E) v i‖^2)
    (g:=fun i => i+k) (by intro a _ b _ h; exact Nat.add_right_cancel h)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (Nat.add_lt_add_right (mem_range.mp ha) _)

/-- Any fixed number of extra occupation factors can be kept in the
tail bound by using higher creation moments. -/
theorem weighted_rare (v : ℕ → E) (hR : 0 < R)
    (h : mass (l+(k+j)) ((up^(k+j) : Mode E) v) ≤ Y^(k+j)) :
    ∑ i ∈ (range l).filter (fun i : ℕ => R/2 ≤ (i:ℝ)), (i+1:ℝ)^j*‖v i‖^2 ≤
      (2*Y^2/R)^k*(Y^2)^j := by
  apply (mul_le_mul_iff_right₀ (pow_pos (by positivity : 0 < R/2) k)).mp
  rw [←mul_assoc,←mul_pow,show R/2*(2*Y^2/R)=Y^2 by field_simp,←pow_add,
    pow_right_comm,mul_sum]
  apply le_trans _ ((creation_moment (k+j) l v).trans
    (pow_le_pow_left₀ (mass_nonneg _ _) h _))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i : ℕ => R/2 ≤ (i:ℝ)) (range l))
    (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro i hi
  have ht := (mem_filter.mp hi).2
  rw [pow_add,mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (ht.trans (le_add_of_nonneg_right zero_le_one)) _

theorem rare (v : ℕ → E) (hR : 0 < R)
    (h : mass (l+k) ((up^k : Mode E) v) ≤ (Real.sqrt R/4)^k) :
    ∑ i ∈ (range l).filter (fun i : ℕ => R/2 ≤ (i:ℝ)), ‖v i‖^2 ≤ (1/8:ℝ)^k := by
  have hh := weighted_rare (j:=0) (k:=k) (l:=l) (Y:=Real.sqrt R/4) v hR h
  rw [div_pow (Real.sqrt R) 4 2,Real.sq_sqrt hR.le,show 2*(R/4^2)/R=1/8 by field_simp; ring] at hh
  simpa using hh

end Squeezing.WaveQuantum
