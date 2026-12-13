module

public import Squeezing.WaveQuantumGrid

@[expose] public section

/-!
# A uniform norm on the two-site occupation box
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {X Y : Block E} {v : ℕ → ℕ → E}
variable {l k : ℕ} {R s c d : ℝ}

def square (l : ℕ) (v : ℕ → ℕ → E) : PiLp 2 (fun _ : Fin l × Fin l => E) :=
  WithLp.toLp 2 (fun p => v p.1 p.2)

def box (l : ℕ) (v : ℕ → ℕ → E) := ‖square l v‖

section
omit [NormedSpace ℂ E]

theorem box_nonneg (l : ℕ) (v : ℕ → ℕ → E) : 0 ≤ box l v := norm_nonneg _

theorem box_sq (l : ℕ) (v : ℕ → ℕ → E) :
    box l v ^ 2 = ∑ i ∈ range l, ∑ j ∈ range l, ‖v i j‖^2 := by
  rw [box,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  simp only [←Fin.sum_univ_eq_sum_range]
  rfl

theorem box_rows (l : ℕ) (v : ℕ → ℕ → E) :
    box l v ^ 2 = ∑ i ∈ range l, mass l (v i)^2 := by
  simp only [mass_sq,box_sq]

theorem box_columns (l : ℕ) (v : ℕ → ℕ → E) :
    box l v ^ 2 = ∑ j ∈ range l, mass l (fun i => v i j)^2 := by
  simp only [mass_sq,box_sq]
  rw [sum_comm]

theorem box_add (l : ℕ) (v w : ℕ → ℕ → E) :
    box l (v+w) ≤ box l v + box l w := norm_add_le (square l v) (square l w)

theorem box_sub (l : ℕ) (v w : ℕ → ℕ → E) :
    box l (v-w) ≤ box l v + box l w := norm_sub_le (square l v) (square l w)
end

theorem box_smul (l : ℕ) (z : ℂ) (v : ℕ → ℕ → E) :
    box l (z • v) = ‖z‖*box l v := norm_smul z (square l v)

theorem box_left (hc : 0 ≤ c) (h : ∀ w, mass l (A w) ≤ c*mass l w) (v : ℕ → ℕ → E) :
    box l (left A v) ≤ c*box l v := by
  rw [←sq_le_sq₀ (box_nonneg _ _) (mul_nonneg hc (box_nonneg _ _)),box_columns,
    mul_pow,box_columns,mul_sum]
  apply sum_le_sum
  intro j _
  rw [←mul_pow]
  exact pow_le_pow_left₀ (mass_nonneg _ _) (h (fun i => v i j)) _

theorem box_right (hc : 0 ≤ c) (h : ∀ w, mass l (A w) ≤ c*mass l w) (v : ℕ → ℕ → E) :
    box l (right A v) ≤ c*box l v := by
  rw [←sq_le_sq₀ (box_nonneg _ _) (mul_nonneg hc (box_nonneg _ _)),box_rows,
    mul_pow,box_rows,mul_sum]
  apply sum_le_sum
  intro i _
  rw [←mul_pow]
  exact pow_le_pow_left₀ (mass_nonneg _ _) (h (v i)) _

theorem box_pair (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha : ∀ w, mass l (A w) ≤ c*mass l w) (hb : ∀ w, mass l (B w) ≤ d*mass l w)
    (v : ℕ → ℕ → E) : box l (pair A B v) ≤ c*d*box l v := by
  rw [pair,mul_apply_eq_comp,mul_assoc]
  exact (box_left hc ha _).trans (mul_le_mul_of_nonneg_left (box_right hd hb _) hc)

theorem factor_mono (hR : 0 < R) {m n : ℕ} (h : m ≤ n) : factor R m ≤ factor R n := by
  unfold factor
  gcongr

theorem split_factor (hR : 0 < R) {m n p : ℕ} (h : m+n=p) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    c*factor R m^m*(d*factor R n^n) ≤ c*d*factor R p^p := by
  rw [mul_mul_mul_comm,←h,pow_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc hd)
  exact mul_le_mul (pow_le_pow_left₀ (factor_nonneg hR _) (factor_mono hR (by omega)) _)
    (pow_le_pow_left₀ (factor_nonneg hR _) (factor_mono hR (by omega)) _)
    (pow_nonneg (factor_nonneg hR _) _) (pow_nonneg (factor_nonneg hR _) _)

end Squeezing.WaveQuantum
