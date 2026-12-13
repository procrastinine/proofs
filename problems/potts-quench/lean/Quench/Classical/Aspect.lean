module

public import Quench.Classical.CylinderLimit
public import Quench.Three.Line.Exterior

/-!
# Exponential projection error for separated point insertions

A single unexcited incoming line gives the infinite cylinder. When
the other period grows, shrinking that exterior arc to one transverse
period costs an exponentially small factor on every remaining line.
The shorter two-spin sum keeps the size of the spin amplitudes in
this bound.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus Spectral RowSpectrum Modular FK

variable {n m : ℕ} [NeZero n] {S : RowSpectrum Colour n}

namespace IsolatedVacuum

local notation "Ω" => (ringVacuum Colour n)
local notation "X" => (Fin n → Colour)

omit [NeZero n] in
theorem exterior_line (h : IsolatedVacuum S) (hm : n ≤ m) (i : X) :
    |(S.line i).square Ω ell ^ m - (if i ∈ Modular.window S origin then 1 else 0)| ≤
      exp (-(1/4)*((m-n:ℕ):ℝ)/n) * (S.line i).square Ω ell ^ n := by
  have hx := (S.line i).square_nonneg Ω ell
  by_cases hi : i ∈ Modular.window S origin
  · rw [h.equal i hi,one_pow,ite_eq_left hi,sub_self,abs_zero]
    positivity
  rw [ite_eq_right hi,sub_zero,abs_of_nonneg (pow_nonneg hx _)]
  have hd := TraceBound.power_upper hx (h.drop i hi) (m-n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (pow_nonneg hx n))
  rw [← pow_add,Nat.sub_add_cancel hm]

omit [NeZero n] in
theorem exterior_size (h : IsolatedVacuum S) (hm : n ≤ m) :
    |S.squareSize ell m - 1| ≤ exp (-(1/4)*((m-n:ℕ):ℝ)/n) * S.squareSize ell n := by
  have he := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ)
    (fun i _ => h.exterior_line hm i))
  simpa only [sum_sub_distrib,Finset.sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,
    mul_one,h.single,Nat.cast_one,← Finset.mul_sum,squareSize] using he

theorem exterior_wave (h : IsolatedVacuum S) (hm : n ≤ m) (ho : S.Orthonormal)
    (hg : 1 ≤ growth Colour normalization n) (f : Colour → ℝ) (t s : ℕ) :
    ‖S.wave ell f t s m - vacuumWave S f t s‖ ≤
      exp (-(1/4)*((m-n:ℕ):ℝ)/n) * SpinTorus.axis normalization f n t n := by
  let P (i : X) := if i ∈ Modular.window S origin then (1:ℝ) else 0
  let q (i b : X) (x : ℝ) :=
    (↑(x * (S.line b).square Ω ell ^ t * ‖S.spin f i b‖^2) : ℂ) *
      star (S.ratio i b ^ s)
  have he : vacuumWave S f t s = ∑ i, ∑ b, q i b (P i) := by
    simp only [q,P,ite_mul,zero_mul,one_mul,apply_ite Complex.ofReal,Complex.ofReal_zero,
      Finset.sum_ite_irrel,sum_const_zero,Finset.sum_ite_mem,univ_inter,vacuumWave]
  rw [he,RowSpectrum.wave,← sum_sub_distrib,axis_expansion calibrated ho,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  have h₁ : (S.line b).square Ω ell ≤ S.base normalization b := by
    rw [S.base_growth calibrated]
    exact le_mul_of_one_le_right ((S.line b).square_nonneg _ _) hg
  have h₂ : (S.line i).square Ω ell ≤ S.base normalization i := by
    rw [S.base_growth calibrated]
    exact le_mul_of_one_le_right ((S.line i).square_nonneg _ _) hg
  have hp := (S.line b).square_nonneg Ω ell
  have hq := (S.line i).square_nonneg Ω ell
  unfold q
  rw [← sub_mul,← Complex.ofReal_sub,← sub_mul,← sub_mul,norm_mul,norm_star,norm_pow,
    S.ratio_norm,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_nonneg (sq_nonneg ‖S.spin f i b‖),abs_of_nonneg (pow_nonneg hp t)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (h.exterior_line hm i) (pow_le_pow_left₀ hp h₁ t)
      (pow_nonneg hp t) (by positivity)) (sq_nonneg _)).trans ?_
  rw [mul_assoc,mul_assoc,← mul_assoc ((S.line i).square Ω ell ^ n)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq h₂ n)
      (pow_nonneg (S.base_nonneg normalization b) t)) (sq_nonneg _)) (Real.exp_pos _).le

end IsolatedVacuum

end Quench.Potts.Three.Magnetic
