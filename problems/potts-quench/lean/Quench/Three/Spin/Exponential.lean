module

public import Quench.Potts.Torus.SquareImprovement
public import Quench.Three.Spin.AllLengths
public import Quench.Three.Short.Point

/-!
# Exponential integrability and a summable contact bound on all sizes

For the three-state model the exponent in the comparison of square
averages can be taken below one. The improvement of local moments
therefore gives a summable estimate even on a single row.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open SpinTorus FK Spectral Real
open scoped Classical

variable {f : Colour → ℝ}

theorem full_positive (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∀ n, 0 < n → 0 < meanSpin normalization f n := by
  obtain ⟨c,hc,h⟩ := spin_lower hf hv (by norm_num : (29:ℝ)/30 < 59/60)
  exact fun n hn => lt_of_lt_of_le (by positivity) (h n hn)

theorem square_exponential (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ s M : ℝ, 0 < s ∧ 0 < M ∧ ∀ n, 0 < n →
      fieldSum normalization f (meanSpin normalization f) n s ≤ M ∧
      fieldSum normalization f (meanSpin normalization f) n (-s) ≤ M := by
  obtain ⟨H⟩ := torus
  obtain ⟨B,_,hB⟩ := all_scales hf hv (by norm_num : (29:ℝ)/30 < 59/60)
  exact SpinTorus.exponential calibrated H (full_positive hf hv)
    (fun _ _ => le_rfl) hB (by norm_num)

theorem short_square (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) : ShortSquare f := by
  obtain ⟨H⟩ := torus
  obtain ⟨B,hb,hB⟩ := all_scales hf hv (by norm_num : (29:ℝ)/30 < 59/60)
  exact fun _ hu _ => moment_scale calibrated H (full_positive hf hv) (fun _ _ => le_rfl)
    hb hB (by norm_num) vacuum_limit hu

end Quench.Potts.Three.Magnetic
end
