import Kpz.Profile.WaveContactUnitScale

/-!
# Adjacent rectangular heights

For equal widths and successive heights, the two square roots of
the spin squares differ by one half. The resulting spectral gap and
the resolvent at one give an inverse moment of order one over the
number of colours.
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Ward

open Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {Z R : Tensor ι d} {J : ℝ}


open RectangleModule

variable [Nonempty ι] [NeZero d] {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {a s : ℕ} (R : RectangleModule ι d a s) (S : RectangleModule κ d (a+1) s)

lemma vertical_pair (ha : a+1 ≤ d) :
    Pair (diagonalAction R.centered S.centered)
      ((auxHom ι κ).mapMatrix R.centered - (siteHom ι κ).mapMatrix S.centered)
      ((2 * (halfWidth a s ^ 2 + halfWidth (a+1) s ^ 2) : ℝ) : ℂ)
      ((halfWidth a s ^ 2 - halfWidth (a+1) s ^ 2 : ℝ) : ℂ)
      ((-(s:ℝ)-d/2:ℝ):ℂ) := by
  have ha' := Nat.le_of_succ_le ha
  refine relative_pair (extend_quadratic (R.centered_quadratic ha') _ conjTranspose_auxHom)
    (extend_quadratic (S.centered_quadratic ha) _ conjTranspose_siteHom)
    ((R.evaluation ha').bracket.extend _) ((S.evaluation ha).bracket.extend _)
    (fun i j k l => aux_site_comm (R.centered i j) (S.centered k l)) ?_
  rw [trace_sub,lift_trace,lift_trace,centered_trace R ha',centered_trace S ha,
    map_smul,map_smul,map_one,map_one]
  push_cast
  module

lemma vertical_unit (ha : a+1 ≤ d) {z : ℝ} (hz : |z| < 1/2) :
    IsUnit (flatten (diagonalAction R.centered S.centered) - (z:ℂ) • 1) := by
  rw [diagonalAction,map_add]
  apply separated_square
    (square_flatten (extend_quadratic (R.centered_quadratic (Nat.le_of_succ_le ha))
      _ conjTranspose_auxHom))
    (square_flatten (extend_quadratic (S.centered_quadratic ha) _ conjTranspose_siteHom))
  · unfold halfWidth
    positivity
  unfold halfWidth
  push_cast
  linarith

theorem vertical_inverse (ha : a+1 ≤ d) (hs : d ≤ s) :
    IsUnit (flatten (diagonalAction R.centered S.centered)) ∧
      normalizedHS (Ring.inverse (flatten (diagonalAction R.centered S.centered)))^2 ≤
        20/(d:ℝ) := by
  have hu := vertical_unit R S ha (z := 0) (by norm_num)
  rw [Complex.ofReal_zero, zero_smul, sub_zero] at hu
  have hz := diagonalAction_star (twoPoint_adjoint (R.centered_quadratic (Nat.le_of_succ_le ha)))
    (twoPoint_adjoint (S.centered_quadratic ha))
  have hv : (flatten (diagonalAction R.centered S.centered)).IsHermitian := by
    rw [Matrix.IsHermitian,flatten_adjoint,hz]
  have hd : (d:ℝ) ≤ s := by exact_mod_cast hs
  refine ⟨hu,(vertical_pair R S ha).inverse_distinct hz ?_ ?_ hd hv hu ?_⟩
  · unfold halfWidth
    nlinarith [sq_nonneg ((s:ℝ)+(↑(a+1):ℝ)), show (0:ℝ) ≤ s*a by positivity,sq_nonneg (a:ℝ)]
  · rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) d]
  intro i
  by_contra! hi
  have hw := vertical_unit R S ha hi
  rw [IsUnit.sub_iff,← Algebra.algebraMap_eq_smul_one,← spectrum.notMem_iff,
    hv.spectrum_eq_image_range] at hw
  exact hw ⟨_,⟨i,rfl⟩,rfl⟩

end Kpz.Profile.Scatter.Ward
