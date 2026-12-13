module

public import Quench.Potts.Pressure.SineField

/-!
# A complex norm bound for the explicit bulk normalization

The coefficient bound on the logarithmic series controls the full
complex value on the closed band. A quadratic bound suffices when
the bulk logarithm is multiplied by an exponentially small term.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset
namespace Quench.Potts

open Real

variable {l : ℝ}

def Bulk.Quadratic (P : Bulk l) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ band, ‖P.φ z‖ ≤ B * (1+|z.im|)^2

namespace Factor

namespace Field

def LinearBound (F : Field) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ w ∈ region, ‖F.f w‖ ≤ B * ‖w‖

theorem LinearBound.single {a : ℝ} (ha : 1 ≤ a) : (Field.single ha).LinearBound :=
  ⟨4 * coeff a,mul_nonneg (by norm_num) (coeff_pos ha).le,fun _ hw => potential_le ha hw⟩

theorem LinearBound.add {F G : Field} (h : F.LinearBound) (h' : G.LinearBound) :
    (F.add G).LinearBound := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,h'⟩ := h'
  refine ⟨C+D,by positivity,fun w hw => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h _ hw) (h' _ hw))

theorem LinearBound.family {ι : Type*} {d : ι → ℝ} (hd : ∀ i, 1 ≤ d i)
    (hs : Summable (fun i => coeff (d i))) : (Field.family hd hs).LinearBound := by
  let C := fun i => 4 * coeff (d i)
  have hc : Summable C := hs.mul_left _
  have hn (i : ι) : 0 ≤ C i := mul_nonneg (by norm_num) (coeff_pos (hd i)).le
  refine ⟨∑' i, C i,tsum_nonneg hn,fun w hw => ?_⟩
  have ht := Field.summable hd hs hw
  rw [← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm ht.norm).trans
    (ht.norm.tsum_le_tsum (fun i => potential_le (hd i) hw) (hc.mul_right _))

theorem LinearBound.quadratic {F : Field} (h : F.LinearBound) (hl : 0 ≤ l) (hl' : l < π/2)
    (hb : F.Boundary l) : (F.bulk hl hl' hb).Quadratic := by
  obtain ⟨C,hc,h⟩ := h
  exact ⟨C,hc,fun z hz => (h _ (curve_mem hz)).trans
    (mul_le_mul_of_nonneg_left (curve_bound hz) hc)⟩

end Field

theorem normalization_quadratic (hl : 0 ≤ l) (hl' : l < π/2) :
    (normalization hl hl').Quadratic := by
  unfold normalization
  split
  · subst l
    exact (Field.LinearBound.single (le_refl 1)).quadratic _ _ _
  · exact ((Field.LinearBound.single _).add
      ((Field.LinearBound.family _ _).add (Field.LinearBound.family _ _))).quadratic _ _ _

end Factor

end Quench.Potts
end
