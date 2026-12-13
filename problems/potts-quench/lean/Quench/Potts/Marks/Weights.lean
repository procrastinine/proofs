module

public import Quench.Potts.Marks.Projection
public import Quench.Potts.Torus.SpinPowerSum

/-!
# Weighted matrix-element bounds in each momentum sector

The Fourier coefficient of the spin covariance controls the spectral
sum over a fixed momentum difference. At a positive time separation
this saves one inverse power. The same argument allows a coincident
time and gives the full sum when momentum is unrestricted.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Real SpinTorus

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {m n N : ℕ} [NeZero n] {l u A : ℝ} {P : Bulk l} (D : Calibrated C P)
  {S : RowSpectrum C n} (h : S.Orthonormal)

local notation "X" => (Fin n → C)

theorem mode_le_axis (S : RowSpectrum C n) (hS : S.Orthonormal) (D : Calibrated C P)
    (f : C → ℝ) (t s : ℕ) (ω : ℂ) :
    S.mode P f t s ω ≤ axis P f n t s := by
  rw [axis_expansion D hS]
  unfold mode
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · exact le_rfl
  exact S.strength_nonneg P f t s i j

variable [NeZero m]
include h D

theorem Orthonormal.mode_power (f : C → ℝ) (i : Fin m) (ω : ℂ)
    (hω : ω^n = 1) (hA : 0 ≤ A) (hu : 1 < u) (hu' : u ≤ 2) (hN : 0 < N)
    (hp : ∀ p : Fin n, |correlation P f i p| ≤
      A * ((N:ℝ)/(max (span i) (span p)+1:ℕ))^u) :
    S.mode P f i.val (m-i.val) ω ≤
      A * (powerSumCost u * ((N:ℝ)/n)) * ((N:ℝ)/(span i+1:ℕ))^(u-1) := by
  refine (h.mode_bound D f i hω).trans ?_
  have he := sum_le_sum (s := univ) fun p _ => hp p
  rw [← Finset.mul_sum] at he
  have hs := he.trans (mul_le_mul_of_nonneg_left (space_sum hu hu' hN (span i)) hA)
  exact (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)).trans_eq (by ring)

omit h D [NeZero m] in
theorem mode_vanish (S : RowSpectrum C n) (P : Bulk l) (f : C → ℝ) (t s : ℕ) {ω : ℂ}
    (hω : ω^n ≠ 1) : S.mode P f t s ω = 0 := by
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ite_eq_right ?_
  rintro rfl
  exact hω (S.ratio_period a b)

theorem Orthonormal.space_bounds (f : C → ℝ) (i : Fin m)
    (hA : 0 ≤ A) (hu : 1 < u) (hu' : u ≤ 2) (hN : 0 < N)
    (hp : ∀ p : Fin n, |correlation P f i p| ≤
      A * ((N:ℝ)/(max (span i) (span p)+1:ℕ))^u) :
    axis P f n i.val (m-i.val) ≤ A * ((N:ℝ)/(span i+1:ℕ))^u ∧
    ∀ ω, S.mode P f i.val (m-i.val) ω ≤
      A * (powerSumCost u * ((N:ℝ)/n)) * ((N:ℝ)/(span i+1:ℕ))^(u-1) := by
  constructor
  · have hv := (le_abs_self _).trans (hp 0)
    have h₀ : span (0:Fin n) = 0 := by simp [span]
    rwa [correlation,axis_point,h₀,_root_.max_zero] at hv
  intro ω
  by_cases he : ω^n = 1
  · exact h.mode_power D f i ω he hA hu hu' hN hp
  rw [S.mode_vanish P f i.val (m-i.val) he]
  have := powerSumCost_pos hu
  positivity

end Quench.Potts.RowSpectrum
