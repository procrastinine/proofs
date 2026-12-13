module

public import Mbl.Localization.WaveCurrent

/-!
# A row norm estimate for fermionic energy currents

After second quantization a single row of a matrix is a product of
a creation operator and an annihilation wave. Its norm and its current
are controlled by the Euclidean norm of that row. Summing over a few
rows, or over rows decaying away from a boundary, gives bounds uniform
in the number of modes.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

variable {I D : Type*} [CStarAlgebra D] {M a b : ℝ}

/-- Simultaneous estimates on an operator and its time derivative
under the Hamiltonian H, in terms of a common bound and a frequency. -/
structure CurrentBound (H X : D) (M a : ℝ) : Prop where
  norm : ‖X‖ ≤ a
  current : ‖X * H - H * X‖ ≤ 2 * M * a

namespace CurrentBound

variable {H X Y : D}

theorem add (hx : CurrentBound H X M a) (hy : CurrentBound H Y M b) :
    CurrentBound H (X + Y) M (a + b) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hx.norm hy.norm), ?_⟩
  rw [add_mul, mul_add, add_sub_add_comm, mul_add]
  exact (norm_add_le _ _).trans (add_le_add hx.current hy.current)

theorem adjoint (hx : CurrentBound H X M a) (hh : IsSelfAdjoint H) :
    CurrentBound H (star X) M a := by
  refine ⟨(norm_star _).le.trans hx.norm, ?_⟩
  have h := hx.current
  rwa [← norm_star, star_sub, star_mul, star_mul, hh.star_eq, norm_sub_rev] at h

theorem mono (hx : CurrentBound H X M a) (hM : 0 ≤ M) (hab : a ≤ b) :
    CurrentBound H X M b :=
  ⟨hx.norm.trans hab, hx.current.trans (mul_le_mul_of_nonneg_left hab (by positivity))⟩

theorem sum (S : Finset I) {f : I → D} {r : I → ℝ}
    (h : ∀ i ∈ S, CurrentBound H (f i) M (r i)) :
    CurrentBound H (∑ i ∈ S, f i) M (∑ i ∈ S, r i) := by
  refine ⟨(norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).norm), ?_⟩
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).current)

end CurrentBound

namespace CAR

variable [Fintype I] [DecidableEq I] {H : Matrix I I ℝ} (F : CAR I D)

theorem row_current (U : Modes H) (hM : 0 ≤ M) (he : ∀ k, |U.energy k| ≤ M)
    (i : I) {v : I → ℝ} (ha : 0 ≤ a) (hv : ∑ j, v j ^ 2 ≤ a ^ 2) :
    CurrentBound (F.lift H) (star (F.c i) * F.wave v) M a := by
  let c := star (F.c i)
  let w := F.wave v
  let T := F.lift H
  have hc : ‖c‖ ≤ 1 := (norm_star _).le.trans (F.norm_le_one _)
  have hw : ‖w‖ ≤ a := F.wave_bound ha hv
  have hc' : ‖c * T - T * c‖ ≤ M := by
    have h := F.c_current U hM he i
    rwa [← norm_star, star_sub, star_mul, star_mul, (F.lift_selfAdjoint U).star_eq,
      norm_sub_rev] at h
  have hw' : ‖w * T - T * w‖ ≤ M * a := F.wave_current U hM he ha hv
  have hi : c * w * T - T * (c * w) =
      c * (w * T - T * w) + (c * T - T * c) * w := by noncomm_ring
  refine ⟨(norm_mul_le _ _).trans ((mul_le_mul hc hw (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)), ?_⟩
  change ‖c * w * T - T * (c * w)‖ ≤ _
  rw [hi]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add ((norm_mul_le _ _).trans (mul_le_mul hc hw' (norm_nonneg _) zero_le_one))
    ((norm_mul_le _ _).trans (mul_le_mul hc' hw (norm_nonneg _) hM))).trans_eq (by ring)

/-- A sum of Euclidean row norms controls both the full many-body norm
and the many-body commutator with the quadratic Hamiltonian. -/
theorem rows_current (U : Modes H) (hM : 0 ≤ M) (he : ∀ k, |U.energy k| ≤ M)
    {E : Matrix I I ℝ} {r : I → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hv : ∀ i, ∑ j, E i j ^ 2 ≤ r i ^ 2) :
    CurrentBound (F.lift H) (F.lift E) M (∑ i, r i) := by
  have h : F.lift E = ∑ i, star (F.c i) * F.wave (E i) := by
    simp only [lift, wave, Finset.mul_sum, mul_smul_comm]
  rw [h]
  exact CurrentBound.sum _ fun i _ => F.row_current U hM he i (hr i) (hv i)

theorem lift_add (E F' : Matrix I I ℝ) : F.lift (E + F') = F.lift E + F.lift F' := by
  simp only [lift, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem lift_transpose (E : Matrix I I ℝ) : F.lift Eᵀ = star (F.lift E) := by
  simp only [lift, Matrix.transpose_apply, star_sum, star_smul, star_trivial, star_mul, star_star]
  exact Finset.sum_comm

end CAR

end Mbl.Localization
