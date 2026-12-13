module

public import Quench.Three.Line.Scale
public import Quench.Potts.Columns.Infinite

/-!
# Summation of the thermal comparison over the entire line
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

theorem lattice_sum {T : ℝ} (ht : 0 < T) :
    Summable (fun j : ℤ => exp (-(j.natAbs:ℝ)/T)) ∧
      (∑' j : ℤ, exp (-(j.natAbs:ℝ)/T)) ≤ 2*(1+T) := by
  let a (j : ℕ) := exp (-(j:ℝ)/T)
  have hp : 0 < 1/T := by positivity
  have hr : exp (-(1/T)) < 1 := exp_lt_one_iff.mpr (by linarith)
  have ha : HasSum a (1-exp (-(1/T)))⁻¹ := by
    refine (hasSum_geometric_of_lt_one (exp_pos _).le hr).congr_fun fun j => ?_
    dsimp [a]
    rw [← exp_nat_mul]
    ring_nf
  have h : (∑' j, a j) ≤ 1+T := by
    rw [ha.tsum_eq, inv_le_iff_one_le_mul₀ (sub_pos.mpr hr),exp_neg]
    have hx := add_one_le_exp (1/T)
    have ht' := mul_le_mul_of_nonneg_left hx ht.le
    rw [mul_add,mul_one_div,div_self ht.ne',mul_one] at ht'
    rw [mul_one_sub,← div_eq_mul_inv,le_sub_comm,div_le_iff₀ (exp_pos _)]
    linarith
  have hx : Summable (fun j : ℕ => a (j+1)) := (summable_nat_add_iff 1).mpr ha.summable
  have hh : (∑' j : ℕ, a (j+1)) ≤ ∑' j, a j :=
    hx.tsum_le_tsum (fun j => exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by push_cast;linarith) ht.le)) ha.summable
  refine ⟨Spatial.summable_abs_index ha.summable,?_⟩
  have hh' : Summable (fun j : ℕ => a (-(↑j+1):ℤ).natAbs) := by
    simpa only [Int.natAbs_neg,Int.natAbs_add_of_nonneg (Int.natCast_nonneg _) zero_le_one,
      Int.natAbs_one,Int.natAbs_natCast] using hx
  rw [tsum_of_nat_of_neg_add_one (f := fun j : ℤ => a j.natAbs) ha.summable hh']
  simp only [Int.natAbs_neg,Int.natAbs_add_of_nonneg (Int.natCast_nonneg _) zero_le_one,
    Int.natAbs_one,Int.natAbs_natCast]
  linarith

theorem total (hM : 0 < M) :
    Summable (fun j : ℤ => cost M j.natAbs) ∧
      (∑' j : ℤ, cost M j.natAbs) ≤ 16386*M*((M:ℝ)^(-(79/80:ℝ))) := by
  obtain ⟨hs,h⟩ := lattice_sum (show 0 < 8192*(M:ℝ) by positivity)
  refine ⟨hs.mul_left _,?_⟩
  rw [show (∑' j : ℤ, cost M j.natAbs) = (M:ℝ)^(-(79/80:ℝ)) *
    ∑' j : ℤ, exp (-(j.natAbs:ℝ)/(8192*M)) from tsum_mul_left]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [show (1:ℝ) ≤ M by exact_mod_cast hM])
    (by positivity)

theorem dominated {a b g : ℤ → ℝ} (ha : Summable a) (hg : Summable g)
    (he : ∀ j : ℤ, |a j - b j| ≤ g j) :
    |(∑' j, a j) - (∑' j, b j)| ≤ ∑' j, g j := by
  have hd : Summable (fun j => a j - b j) :=
    hg.of_norm_bounded fun j => by rw [Real.norm_eq_abs];exact he j
  have hb : Summable b := by simpa only [sub_sub_cancel] using ha.sub hd
  rw [← ha.tsum_sub hb,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hd.norm).trans (hd.norm.tsum_le_tsum
    (fun j => (Real.norm_eq_abs _).le.trans (he j)) hg)

theorem compare {a b : ℤ → ℝ} (hM : 0 < M) (hC : 0 ≤ C) (ha : Summable a)
    (he : ∀ j : ℤ, |a j - b j| ≤ C * cost M j.natAbs) :
    |(∑' j, a j)/M - (∑' j, b j)/M| ≤ 16386*C*(M:ℝ)^(-(79/80:ℝ)) := by
  obtain ⟨hs,hu⟩ := total hM
  rw [← sub_div,abs_div,abs_of_pos (show (0:ℝ) < M by positivity),div_le_iff₀ (by positivity)]
  refine (dominated ha (hs.mul_left C) he).trans ?_
  rw [tsum_mul_left]
  linarith [mul_le_mul_of_nonneg_left hu hC]

theorem cos_le (x a b : ℝ) : |cos x * a - cos x * b| ≤ |a-b| := by
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

end Window

end Quench.Potts.Three.Magnetic
end
