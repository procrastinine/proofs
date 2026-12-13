module

public import Quench.Potts.Marks.Spectrum
public import Quench.Potts.Torus.SquarePower

/-!
# Finite positive spectral measure for a block of side j

The time separation inside an observation block is always shorter
than the block side. Factoring out the exterior propagation beyond
that side gives one positive measure for every time period at least
j, on the same eigenlines as the Hamiltonian.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Heat SpinTorus

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n m j : ℕ} [NeZero n] {l : ℝ} {P : Bulk l}
  {S : RowSpectrum C n} (h : S.Orthonormal) (D : Calibrated C P)

local notation "X" => (Fin n → C)

def pairBlock (S : RowSpectrum C n) (P : Bulk l) (f : C → ℝ)
    (j m : ℕ) (i k : Fin n → C) :=
  Heat.window j m fun t s => S.base P i^s * S.base P k^t * ‖S.entry (sample j f) i k‖^2

omit [Nonempty C] in
theorem pairBlock_nonneg (S : RowSpectrum C n) (P : Bulk l) (f : C → ℝ)
    (j m : ℕ) (i k : X) : 0 ≤ S.pairBlock P f j m i k :=
  window_nonneg (fun _ _ => mul_nonneg
    (mul_nonneg (pow_nonneg (S.base_nonneg _ _) _) (pow_nonneg (S.base_nonneg _ _) _))
      (sq_nonneg _)) _ _

omit [Nonempty C] in
theorem pairBlock_factor (S : RowSpectrum C n) (P : Bulk l) (f : C → ℝ)
    (hj : j ≤ m) (i k : X) :
    S.pairBlock P f j m i k = S.pairBlock P f j j i k * S.base P i^(m-j) := by
  simp only [pairBlock,Heat.window,← intervalMean_mul]
  refine intervalMean_ext fun a => intervalMean_ext fun b => ?_
  have hd := distance_lt a b
  rw [show m - distance a b = j - distance a b + (m-j) by omega,pow_add]
  ring

include h D

theorem Orthonormal.moment_pairs (f : C → ℝ) (j m : ℕ) :
    moment P f n m j = ∑ i, ∑ k, S.pairBlock P f j m i k := by
  simp only [moment_eq,blockSum,block,Heat.window,h.positive_expansion D,
    intervalMean_sum,pairBlock]

theorem Orthonormal.moment_expansion (f : C → ℝ) (j : ℕ) :
    ∃ w : X → ℝ, (∀ i, 0 ≤ w i) ∧
      ∀ m : ℕ, j ≤ m → moment P f n m j = ∑ i, w i * S.base P i^(m-j) := by
  refine ⟨fun i => ∑ k, S.pairBlock P f j j i k,
    fun i => sum_nonneg fun k _ => S.pairBlock_nonneg P f j j i k,fun m hm => ?_⟩
  simp only [h.moment_pairs D,S.pairBlock_factor P f hm,Finset.sum_mul]

end Quench.Potts.RowSpectrum
