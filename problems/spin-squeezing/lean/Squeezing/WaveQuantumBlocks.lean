module

public import Squeezing.WaveQuantumSource

@[expose] public section

/-!
# Variation of number-basis blocks from creation and annihilation
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {ψ : ℕ → E} {r n m l q : ℕ} {R D c d : ℝ}

/-- A column version of the two commutator bounds on an occupation
box. The column may have an arbitrary spectator vector. -/
structure Variation (l : ℕ) (D : ℝ) (A : Mode E) : Prop where
  positive : 0 ≤ D
  control : ∀ b k, k < l → ∀ w : E, mass l (bracket (letter b) A (source k w)) ≤ D*‖w‖

theorem Variation.centered (h : Variation l D A) : Variation l D (center A) := by
  refine ⟨h.positive,?_⟩
  intro b k hk w
  rw [bracket_center A _ (lift_letter _ _)]
  exact h.control b _ hk w

theorem diagonal_difference (A : Mode E) (k : ℕ) (w : E) :
    bracket down A (source (k+1) w) k =
      (Real.sqrt (k+1):ℂ) • (A (source (k+1) w) (k+1)-A (source k w) k) := by
  change down (A (source (k+1) w)) k-A (down (source (k+1) w)) k = _
  rw [down_apply,down_source_succ,map_smul,Pi.smul_apply,smul_sub]

theorem block_identity (A : Mode E) (i k : ℕ) (w : E) :
    ((i:ℂ)-k) • A (source k w) i =
      (Real.sqrt i:ℂ) • bracket down A (source k w) (i-1) +
      (Real.sqrt k:ℂ) • bracket up A (source (k-1) w) i := by
  have he : up*bracket down A + bracket up A*down = up*down*A - A*(up*down) := by
    simp only [bracket,mul_sub,sub_mul,mul_assoc]
    abel
  have hh := congrArg (fun x : Mode E => x (source k w) i) he
  have hk : up (down (source k w)) = (k:ℂ) • source k w := by
    funext j
    rw [up_down,Pi.smul_apply,source]
    split
    · subst j; rfl
    rw [smul_zero,smul_zero]
  change up (bracket down A (source k w)) i + bracket up A (down (source k w)) i =
    up (down (A (source k w))) i - A (up (down (source k w))) i at hh
  rw [hk,up_apply,down_source,up_down,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply] at hh
  rw [sub_smul,hh]

theorem sqrt_increment (k : ℕ) :
    1 ≤ Real.sqrt (k+1)*(2*Real.sqrt (k+1)-2*Real.sqrt k) := by
  have hh := sq_nonneg (Real.sqrt (k+1)-Real.sqrt k)
  nlinarith only [hh,Real.sq_sqrt (by positivity : (0:ℝ) ≤ k+1),
    Real.sq_sqrt (Nat.cast_nonneg k)]

theorem Variation.diagonal (h : Variation l D A) (hz : ∀ w : E, A (source 0 w) 0 = 0)
    {k : ℕ} (hk : k < l) (w : E) :
    ‖A (source k w) k‖ ≤ 2*Real.sqrt k*(D*‖w‖) := by
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    have hh := (value_mass _ k (show k < l by omega)).trans (h.control false _ hk w)
    rw [letter,diagonal_difference,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)] at hh
    have hp : 0 < Real.sqrt (k+1) := by positivity
    have h0 := mul_nonneg h.positive (norm_nonneg w)
    have he := mul_le_mul_of_nonneg_right (sqrt_increment k) h0
    have hf := (mul_le_mul_iff_right₀ hp).mp
      (hh.trans (by rw [←mul_assoc]; simpa only [one_mul] using he :
        D*‖w‖ ≤ Real.sqrt (k+1)*((2*Real.sqrt (k+1)-2*Real.sqrt k)*(D*‖w‖))))
    rw [Nat.cast_succ]
    linarith only [hf,ih (by omega),
      norm_sub_norm_le (A (source (k+1) w) (k+1)) (A (source k w) k)]

theorem separation {i k : ℕ} (h : i ≠ k) :
    1 ≤ ((i:ℝ)-k)^2 ∧ (i:ℝ) ≤ (k+1)*((i:ℝ)-k)^2 := by
  have hg : (i:ℝ)-k ≤ -1 ∨ 1 ≤ (i:ℝ)-k := by
    rcases lt_or_gt_of_ne h with hl|hl
    · have hx : (i:ℝ)+1 ≤ k := by exact_mod_cast hl
      exact Or.inl (by linarith)
    have hx : (k:ℝ)+1 ≤ i := by exact_mod_cast hl
    exact Or.inr (by linarith)
  have ht : 1 ≤ ((i:ℝ)-k)^2 := by rcases hg with hu|hu <;> nlinarith
  have hp : (i:ℝ)-k ≤ ((i:ℝ)-k)^2 := by rcases hg with hu|hu <;> nlinarith
  exact ⟨ht,by nlinarith only [hp,
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]⟩

theorem off_diagonal {i k : ℕ} (hi : i ≠ k) {x y z : E}
    (h : ((i:ℂ)-k) • x = (Real.sqrt i:ℂ) • y + (Real.sqrt k:ℂ) • z) :
    ‖x‖^2 ≤ 2*(k+1:ℝ)*(‖y‖^2+‖z‖^2) := by
  obtain ⟨hh,hf⟩ := separation hi
  have ht : (k:ℝ) ≤ (k+1)*((i:ℝ)-k)^2 := by
    exact (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity) hh)
  apply (mul_le_mul_iff_right₀ (one_pos.trans_le hh)).mp
  rw [←sq_abs ((i:ℝ)-k),←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub,
    Complex.ofReal_natCast,Complex.ofReal_natCast,←mul_pow,←norm_smul,h]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  have hs (n : ℕ) (u : E) : ‖(Real.sqrt n:ℂ) • u‖^2 = n*‖u‖^2 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  have hv := mul_le_mul_of_nonneg_right hf (sq_nonneg ‖y‖)
  have hw := mul_le_mul_of_nonneg_right ht (sq_nonneg ‖z‖)
  rw [←Complex.ofReal_natCast,←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  nlinarith only [hv,hw,hs i y,hs k z,
    sq_nonneg (‖(Real.sqrt i:ℂ) • y‖-‖(Real.sqrt k:ℂ) • z‖)]

end Squeezing.WaveQuantum
