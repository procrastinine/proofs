module

public import Quench.Headline.Network
public import Quench.Network.Seam

/-!
# A change of the boundary condition measures the first energy gap
-/

@[expose] public section
noncomputable section

open Filter Topology Matrix Real

namespace Quench.Headline

open FK.Network.Fourier

theorem twisted_bridge {q n : ℕ} (k : Fin n → Fin (q+1)) :
    twistedRing k = twisted (Q := q+1) (finRotate n) k := by
  ext a b
  rw [twistedRing,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,Matrix.diagonal_apply,transverse_eq]
  change (2:ℝ) * _ - _ - _ =
    (2 - Potts.q (Fin (q+1)) * Potts.δ (b j+k j) (b ((finRotate n).symm j))) *
      Potts.δ a b - Potts.recolour j a b
  by_cases hab : a = b
  · subst b
    by_cases h : a j+k j = a ((finRotate n).symm j) <;>
      simp [h,Potts.q,Potts.δ]
  simp [hab,Potts.δ]

end Quench.Headline
end
