module

public import Squeezing.WaveQuantumHPDiagonal
public import Squeezing.WaveQuantumHPPhysical

@[expose] public section

/-!
# The untruncated Hamiltonian error on a bond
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

variable {u v : Config ι → ℂ} {a b L R : ℝ} {k r : ℕ}

variable {l : ι} {w : Config ι → ℝ} {c d : ℝ}

variable {J U : ℝ}

def size (M : ℕ) : ℝ := M/2
def longitudinal (M n : ℕ) := (M:ℝ)⁻¹*level M n

theorem size_pos (hm : 0 < M) : 0 < size M := by unfold size; positivity

theorem longitudinal_bound (hm : 0 < M) (n : ℕ) : |longitudinal M n| ≤ 1 := by
  rw [longitudinal,abs_mul,abs_inv,abs_of_nonneg (Nat.cast_nonneg _),
    inv_mul_le_iff₀ (by positivity),mul_one]
  exact level_abs _ _

theorem axial_matrix (M : ℕ) (i : ι) : matrix M i .x = mult (fun m => longitudinal M (m i)) := by
  apply LinearMap.ext
  intro v
  funext m
  rw [matrix,normalized,cartesian,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,axial_apply,
    mult_apply,longitudinal,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,mul_assoc]

def remainder (M : ℕ) (i j : ι) (m : Config ι) :=
  size M*(longitudinal M (m i)*longitudinal M (m j))-size M+(m i:ℝ)+m j

theorem remainder_bound (hm : 0 < M) (i j : ι) (m : Config ι) :
    |remainder M i j m| ≤ load M i j m := by
  unfold remainder load
  have he : |size M*(longitudinal M (m i)*longitudinal M (m j))| ≤ size M := by
    rw [abs_mul,abs_mul,abs_of_pos (size_pos hm)]
    exact mul_le_of_le_one_right (size_pos hm).le
      ((mul_le_of_le_one_right (abs_nonneg _) (longitudinal_bound hm _)).trans (longitudinal_bound hm _))
  rw [abs_le] at he ⊢
  unfold size at *
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (m i), Nat.cast_nonneg (α:=ℝ) (m j)]

def freeField (i : ι) (a : Bool) := onSite i (free a)
def actual (M : ℕ) (i : ι) (a : Bool) := onSite i (physical (size M) a)

def fieldDiff (M : ℕ) (i : ι) (a : Bool) := actual M i a-freeField i a

def cross (M : ℕ) (i j : ι) (a : Bool) :=
  actual M i a*actual M j a-freeField i a*freeField j a

/-- The longitudinal contribution subtracts the constant and linear
occupation terms even above the last spin level. -/
def raw (M : ℕ) (i j : ι) (J U : ℝ) :=
  Complex.ofReal (-J/2) • (mult (remainder M i j)+cross M i j false) +
  Complex.ofReal (-U/2) • cross M i j true

theorem field_bound (hm : 0 < M) (i : ι) (a : Bool) :
    Relative M i i 8 (fieldDiff M i a) := by
  have hl : i=i ∨ i=i := .inl rfl
  exact ((letter_physical M hl a (size_pos hm)).sub (letter_free M hl a)).relative.grow
    (by norm_num)

theorem cross_bound (hm : 0 < M) (i j : ι) (a : Bool) :
    Relative M i j 32 (cross M i j a) := by
  have hi : i=i ∨ i=j := .inl rfl
  have hj : j=i ∨ j=j := .inr rfl
  have hp := (letter_physical M hi a (size_pos hm)).mul (letter_physical M hj a (size_pos hm))
  have hf := (letter_free M hi a).mul (letter_free M hj a)
  exact (hp.sub hf).grow (by norm_num)

/-- The bound uses the number operators of the incident sites alone
and includes diagonal axial interactions by taking `i=j`. -/
theorem raw_bound (hm : 0 < M) (i j : ι) (J U : ℝ) :
    Relative M i j (17*(|J|+|U|)) (raw M i j J U) := by
  have hx := relative_mult (remainder_bound hm i j)
  have hy := cross_bound hm i j false
  have hz := cross_bound hm i j true
  apply (((hx.add hy).scale _).add (hz.scale _)).grow
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_nonneg J,abs_nonneg U]

end HP
end Spin
end Squeezing.WaveQuantum
