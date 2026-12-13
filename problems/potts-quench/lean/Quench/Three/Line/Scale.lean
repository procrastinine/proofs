module

public import Quench.Three.Line.Exterior
public import Quench.Three.TimeMode

/-!
# A common error bound near the marks and in the spatial tails
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open SpinTorus RowSpectrum Real Spectral
open scoped Classical

variable {M m l : ℕ} {f : Colour → ℝ}
local notation "Ω₀" => (ringVacuum Colour M)
local notation "X" => (Fin M → Colour)

namespace Window

def near (M j : ℕ) := (j:ℝ) ≤ 32*M*log M

def cost (M j : ℕ) := (M:ℝ)^(-(79/80:ℝ))*exp (-(j:ℝ)/(8192*M))

theorem central_wide (hM : 0 < M) (hj : 2*(j:ℝ) ≤ 65*M*log M) :
    (M:ℝ)^(-(119/120:ℝ)) ≤ cost M j := by
  have hp : (0:ℝ) < M := by positivity
  rw [cost,Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp,← exp_add,exp_le_exp]
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem central (hM : 0 < M) (hj : near M j) :
    (M:ℝ)^(-(119/120:ℝ)) ≤ cost M j :=
  central_wide hM (by unfold near at hj;linarith [Nat.cast_nonneg (α := ℝ) j])

theorem outer (hM : 0 < M) (hj : ¬near M j) :
    exp (-(j:ℝ)/(8*M)) ≤ cost M j := by
  have hp : (0:ℝ) < M := by positivity
  rw [cost,Real.rpow_def_of_pos hp,← exp_add,exp_le_exp]
  apply le_of_mul_le_mul_right _ hp
  field_simp
  unfold near at hj
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem large (hM : 0 < M) {b : ℝ} (hx : 1 ≤ b) :
    (M:ℝ)^(-b) ≤ (M:ℝ)^(-(119/120:ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ M by omega)) (by linarith)

def circumference (M : ℕ) := ⌈64*M*log (M:ℝ)⌉₊

theorem log_length (A : ℝ) :
    ∀ᶠ M : ℕ in atTop, A ≤ log (M:ℝ) :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop A)

theorem size : ∀ᶠ M : ℕ in atTop, M ≤ circumference M ∧
    (circumference M:ℝ) ≤ 65*M*log M := by
  filter_upwards [eventually_gt_atTop 0,log_length 1] with M hM hh
  have hu : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hx := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg M)
  unfold circumference
  constructor
  · exact_mod_cast le_trans (show (M:ℝ) ≤ 64*M*log M by linarith)
      (Nat.le_ceil (64*M*log (M:ℝ)))
  exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ 64*M*log (M:ℝ))).le.trans (by linarith)

theorem margin (hj : near M j) (hl : circumference M ≤ l) :
    32*M*log (M:ℝ) ≤ (l:ℝ) - j := by
  have hh := (Nat.le_ceil (64*M*log (M:ℝ))).trans
    (show (circumference M:ℝ) ≤ l by exact_mod_cast hl)
  unfold near at hj
  linarith

theorem margin_nat (h₁ : 1 ≤ log (M:ℝ)) (hj : near M j)
    (hl : circumference M ≤ l) : j+M ≤ l := by
  have he := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg M)
  exact_mod_cast (show (j:ℝ)+M ≤ l by linarith [margin hj hl])

end Window

end Quench.Potts.Three.Magnetic
end
