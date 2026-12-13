module

public import Quench.Three.Line.Sum
public import Quench.Three.Line.Relative

/-!
# Total mass of the one-period error bound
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

namespace Period

variable [NeZero M]

theorem row_mass (hf : ∑ i, f i = 0) (M : ℕ) [NeZero M] :
    Summable (fun i : ℤ => row f M i.natAbs) ∧
      (∑' i : ℤ, row f M i.natAbs) ≤ 2*M*meanSpin normalization f M := by
  have hz (j : ℕ) (h : j ∉ range M) : row f M j = 0 := by
    rw [row,dite_eq_right (mt mem_range.mpr h)]
  have hs : Summable (row f M) := summable_of_ne_finset_zero hz
  have he : (∑' j : ℕ, row f M j) = M * meanSpin normalization f M := by
    rw [tsum_eq_sum hz,← Fin.sum_univ_eq_sum_range (row f M),sum_row]
  have ht : Summable (fun j : ℕ => row f M (-(↑j+1):ℤ).natAbs) := by
    simpa only [Int.natAbs_neg,Int.natAbs_add_of_nonneg (Int.natCast_nonneg _) zero_le_one,
      Int.natAbs_one,Int.natAbs_natCast] using (summable_nat_add_iff 1).mpr hs
  refine ⟨Spatial.summable_abs_index hs,?_⟩
  rw [tsum_of_nat_of_neg_add_one (f := fun j : ℤ => row f M j.natAbs) hs ht]
  simp only [Int.natAbs_neg,Int.natAbs_add_of_nonneg (Int.natCast_nonneg _) zero_le_one,
    Int.natAbs_one,Int.natAbs_natCast]
  have h := hs.sum_add_tsum_nat_add 1
  rw [sum_range_one] at h
  linarith [row_nonneg (M := M) hf 0]

def series (f : Colour → ℝ) (M : ℕ) [NeZero M] (i : ℤ) :=
  row f M i.natAbs + exp (-(i.natAbs:ℝ)/(8*M)) * meanSpin normalization f M

theorem series_mass (hf : ∑ i, f i = 0) (M : ℕ) [NeZero M] :
    Summable (series f M) ∧
      (∑' i : ℤ, series f M i) ≤ 20*M*meanSpin normalization f M := by
  have hm := NeZero.pos M
  obtain ⟨hs,hu⟩ := row_mass hf M
  obtain ⟨he,hv⟩ := Window.lattice_sum (show 0 < 8*(M:ℝ) by positivity)
  refine ⟨hs.add (he.mul_right _),?_⟩
  unfold series
  rw [hs.tsum_add (he.mul_right _),tsum_mul_right]
  have hx : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hh : (∑' j : ℤ, exp (-(j.natAbs:ℝ)/(8*M))) ≤ 18*M := by linarith
  linarith [mul_le_mul_of_nonneg_right hh (meanSpin_nonneg calibrated f M)]

def aspect (M L : ℕ) := exp (1/4-(L:ℝ)/(16*M))

theorem split (hf : ∑ i, f i = 0) (L : ℕ) (i : ℤ) :
    factor M L i.natAbs * (row f M i.natAbs + meanSpin normalization f M) ≤
      aspect M L * series f M i := by
  rw [factor,sub_eq_add_neg (1/4-_),exp_add,← neg_div,series,aspect,mul_assoc,mul_add
    (exp (-_/_))]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (exp_pos _).le
  exact mul_le_of_le_one_left (row_nonneg hf _) (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)))

end Period

end Quench.Potts.Three.Magnetic
end
