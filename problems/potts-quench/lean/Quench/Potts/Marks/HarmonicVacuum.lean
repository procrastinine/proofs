module

public import Quench.Potts.Marks.Harmonic
public import Quench.Three.Spin.Limits

/-!
# Projected harmonics of a vacuum two-spin pair

The signed angular harmonic picks out one physical momentum
difference. Selecting the incoming vacuum window then leaves one
power of the normalized square transfer at the outgoing level.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Real

theorem harmonic_power (k : ℤ) (t : ℝ) (j : ℕ) :
    harmonic k t ^ j = harmonic k (j*t) := by
  rw [harmonic,harmonic,← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
  congr 1
  ring

theorem harmonic_period (k : ℤ) (M : ℕ) [NeZero M] :
    harmonic k (1/(M:ℝ)) ^ M = 1 := by
  rw [harmonic_power,mul_one_div,div_self (by exact_mod_cast NeZero.ne M),harmonic,
    Complex.ofReal_one,mul_one,show -(2*π:ℂ) * Complex.I * k =
      ↑(-k) * (2*π*Complex.I) by push_cast;ring,Complex.exp_int_mul_two_pi_mul_I]

namespace RowSpectrum

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {M L : ℕ} [NeZero M] {l : ℝ} {P : Bulk l}

def squareEntry (S : RowSpectrum C M) (l : ℝ) (f : C → ℝ) (k : ℤ) (j u : ℕ)
    (i b : Fin M → C) :=
  if S.ratio i b = harmonic k (1/(M:ℝ)) then
    (S.line i).square (ringVacuum C M) l ^ u *
      (S.line b).square (ringVacuum C M) l ^ j * ‖S.spin f i b‖^2
  else 0

def squareMode (S : RowSpectrum C M) (l : ℝ) (f : C → ℝ) (k : ℤ) (j u : ℕ) :=
  ∑ i, ∑ b, S.squareEntry l f k j u i b

def squareSize (S : RowSpectrum C M) (l : ℝ) (L : ℕ) :=
  ∑ i, (S.line i).square (ringVacuum C M) l ^ L

end RowSpectrum

namespace Three.Magnetic

open Modular Spectral

variable {M : ℕ} [NeZero M]

def vacuumMode (S : RowSpectrum Colour M) (f : Colour → ℝ) (k : ℤ) (j : ℕ) : ℝ :=
  ∑ i ∈ Modular.window S origin, ∑ b,
    if S.ratio i b = harmonic k (1/(M:ℝ)) then
      (S.line b).square (ringVacuum Colour M) ell ^ j * ‖S.spin f i b‖^2
    else 0

def vacuumSample (S : RowSpectrum Colour M) (f : Colour → ℝ) (k : ℤ) (p : ℝ) :=
  (∑' j : ℤ, cos (p*j) * vacuumMode S f k j.natAbs) / (M:ℝ)

theorem vacuumMode_nonneg (S : RowSpectrum Colour M) (f : Colour → ℝ) (k : ℤ) (j : ℕ) :
    0 ≤ vacuumMode S f k j := by
  refine sum_nonneg fun i _ => sum_nonneg fun b _ => ?_
  exact ite_nonneg (mul_nonneg (pow_nonneg ((S.line b).square_nonneg _ _) _)
    (sq_nonneg _)) le_rfl

end Three.Magnetic

end Quench.Potts
