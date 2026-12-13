module

public import Quench.Three.Line.Mode

/-!
# Removing the outer propagation in each angular harmonic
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

namespace IsolatedVacuum

variable (h : IsolatedVacuum S)
include h

theorem residue (ho : S.Orthonormal) (hv : FK.spinVariance f = 1)
    (k : ℤ) (j : ℕ) (hl : M ≤ l) (i : X) :
    |(S.line i).square Ω₀ ell ^ l * outgoing S f k j i -
      (S.line i).square Ω₀ ell ^ (j+l) * vacuumMode S f k j| ≤
        exp (-(1/4)*((l-M:ℕ):ℝ)/M) * q Colour * (S.line i).square Ω₀ ell ^ M := by
  have hx := (S.line i).square_nonneg Ω₀ ell
  have hq : 0 ≤ q Colour := Nat.cast_nonneg _
  by_cases hi : i ∈ Modular.window S origin
  · have he : vacuumMode S f k j = outgoing S f k j i := by
      obtain ⟨a,ha⟩ := card_eq_one.mp h.single
      rw [ha,mem_singleton] at hi
      subst i
      change (∑ i ∈ Modular.window S origin, outgoing S f k j i) = _
      rw [ha,sum_singleton]
    rw [he,h.equal i hi,one_pow,one_pow,sub_self,abs_zero]
    positivity
  have hd := TraceBound.power_upper hx (h.drop i hi) (l-M)
  have h₁ : (S.line i).square Ω₀ ell ^ l ≤
      exp (-(1/4)*((l-M:ℕ):ℝ)/M) * (S.line i).square Ω₀ ell ^ M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (pow_nonneg hx M))
    rw [← pow_add,Nat.sub_add_cancel hl]
  have h₂ := (pow_le_pow_of_le_one hx ((S.line i).square_le_one Ω₀ ell_pos.le ell_upper)
    (Nat.le_add_left l j)).trans h₁
  rw [mul_right_comm _ (q Colour)]
  apply abs_sub_le_iff.mpr
  constructor
  · exact (sub_le_self _ (mul_nonneg (by positivity) (vacuumMode_nonneg _ _ _ _))).trans
      (mul_le_mul h₁ (outgoing_le ho hv k j i) (outgoing_nonneg _ _ _ _ _) (by positivity))
  exact (sub_le_self _ (mul_nonneg (by positivity) (outgoing_nonneg _ _ _ _ _))).trans
    (mul_le_mul h₂ (h.vacuum_le ho hv k j) (vacuumMode_nonneg _ _ _ _) (by positivity))

theorem exterior (ho : S.Orthonormal) (hv : FK.spinVariance f = 1)
    (k : ℤ) (j : ℕ) (hl : M ≤ l) :
    |S.squareMode ell f k j l / S.squareSize ell (j+l) - vacuumMode S f k j| ≤
      exp (-(1/4)*((l-M:ℕ):ℝ)/M) * q Colour * S.squareSize ell M := by
  have hz := S.squareSize_ge calibrated (j+l)
  have hp := zero_lt_one.trans_le hz
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp]
  refine (div_le_self (abs_nonneg _) hz).trans ?_
  rw [mode_outgoing,squareSize,Finset.sum_mul,← sum_sub_distrib,squareSize,Finset.mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h.residue ho hv k j hl i)

end IsolatedVacuum

theorem central_size :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ M : ℕ in atTop, ∀ S : RowSpectrum Colour M,
      S.squareSize ell M ≤ U := by
  obtain ⟨H⟩ := torus
  obtain ⟨U,hU,h⟩ := square_bounded calibrated H
  refine ⟨U,hU,?_⟩
  filter_upwards [growth_ge,eventually_gt_atTop 0] with n hn hn'
  intro S
  have h₁ := zero_le_one.trans (S.squareSize_ge calibrated n)
  exact (le_mul_of_one_le_right h₁
    (show 1 ≤ growth Colour normalization n ^ n from one_le_pow₀ hn)).trans
    ((S.squareSize_mul calibrated n).le.trans (h n hn'))

end Quench.Potts.Three.Magnetic
end
