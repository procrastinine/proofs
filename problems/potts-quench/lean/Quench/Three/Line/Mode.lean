module

public import Quench.Three.Line.Gap

/-!
# Positive time harmonics and their spatial decay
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

variable [NeZero M] {S : RowSpectrum Colour M}

def outgoing (S : RowSpectrum Colour M) (f : Colour → ℝ) (k : ℤ) (j : ℕ) (i : X) :=
  ∑ b, if S.ratio i b = harmonic k (1/(M:ℝ)) then
    (S.line b).square Ω₀ ell ^ j * ‖S.spin f i b‖^2 else 0

theorem mode_outgoing (S : RowSpectrum Colour M) (f : Colour → ℝ) (k : ℤ) (j u : ℕ) :
    S.squareMode ell f k j u = ∑ i, (S.line i).square Ω₀ ell ^ u * outgoing S f k j i := by
  simp only [squareMode,outgoing,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  unfold squareEntry
  split <;> simp [mul_assoc]

theorem outgoing_nonneg (S : RowSpectrum Colour M) (f : Colour → ℝ) (k : ℤ) (j : ℕ) (i : X) :
    0 ≤ outgoing S f k j i := sum_nonneg fun b _ =>
  ite_nonneg (mul_nonneg (pow_nonneg ((S.line b).square_nonneg _ _) _) (sq_nonneg _)) le_rfl

theorem outgoing_le (ho : S.Orthonormal) (hf : FK.spinVariance f = 1) (k : ℤ) (j : ℕ) (i : X) :
    outgoing S f k j i ≤ q Colour := by
  refine le_trans ?_ (ho.spin_row f (unit_spin_bound hf) i)
  refine sum_le_sum fun b _ => ?_
  split_ifs
  · exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ((S.line b).square_nonneg _ _)
      ((S.line b).square_le_one _ ell_pos.le ell_upper))
  exact sq_nonneg _

namespace IsolatedVacuum

variable (h : IsolatedVacuum S)
include h

theorem vacuum_le (ho : S.Orthonormal) (hv : FK.spinVariance f = 1) (k : ℤ) (j : ℕ) :
    vacuumMode S f k j ≤ q Colour := by
  refine (sum_le_sum fun i _ => outgoing_le ho hv k j i).trans_eq ?_
  rw [sum_const,h.single,one_smul]

theorem projected (ho : S.Orthonormal) (hv : FK.spinVariance f = 1)
    (hz : ∀ i ∈ Modular.window S origin, ∀ b ∈ Modular.window S origin, S.spin f i b = 0)
    (k : ℤ) (j : ℕ) :
    vacuumMode S f k j ≤ exp (-(1/4)*(j:ℝ)/M) * q Colour := by
  have h₁ (i) (hi : i ∈ Modular.window S origin) :
      outgoing S f k j i ≤ exp (-(1/4)*(j:ℝ)/M) * q Colour := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (ho.spin_row f (unit_spin_bound hv) i) (exp_pos _).le)
    rw [Finset.mul_sum]
    refine sum_le_sum fun b _ => ?_
    split_ifs
    · by_cases hb : b ∈ Modular.window S origin
      · simp [hz i hi b hb]
      exact mul_le_mul_of_nonneg_right
        (TraceBound.power_upper ((S.line b).square_nonneg _ _) (h.drop b hb) _) (sq_nonneg _)
    positivity
  exact (sum_le_sum h₁).trans_eq (by rw [sum_const,h.single,one_smul])

end IsolatedVacuum

theorem projected_decay (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1) :
    ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] (S : RowSpectrum Colour M), S.Orthonormal →
      ∀ k j, vacuumMode S f k j ≤ exp (-(1/4)*(j:ℝ)/M) * q Colour := by
  filter_upwards [square_gap,neutral_pair origin origin (.inl rfl) (.inl rfl) f hf]
    with m hm he
  intro _ S ho
  exact (hm S).projected ho hv (he S)

end Quench.Potts.Three.Magnetic
end
