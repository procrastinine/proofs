import Kpz.Profile.ScatterBoundaryRows
import Kpz.Profile.ScatterAdjacentWeightsExact

/-!
# The endpoint gate and its two comparison products

The two neighboring radii are one half above and below the original
radius. At real rapidity their two normalizing factors multiply to the
same number as the normalizing factor of the conjugate pair.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily Kpz.Rows Kpz.Rows.Gate

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d n a s b t c r : ℕ} [NeZero d]

lemma endpoint_denominator (u r : ℝ) :
    Real.sqrt (u^2+(r+1/2)^2) * Real.sqrt (u^2+(r-1/2)^2) = pairDen r u 1 := by
  rw [← Real.sqrt_mul (by positivity)]
  have he : (u^2+(r+1/2)^2) * (u^2+(r-1/2)^2) = pairDen r u 1 ^ 2 := by
    rw [pairDen_sq]
    ring
  rw [he, Real.sqrt_sq (show 0 ≤ pairDen r u 1 from norm_nonneg _)]

variable (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)

set_option maxHeartbeats 500000 in
lemma tensor_gate (A : RectangleModule ι d b t) (B : RectangleModule κ d c r)
    (hb : b ≤ d) (hc : c ≤ d) (ht : 1 ≤ t+b) (hr : 1 ≤ r+c)
    (hp : t+b = s+a+1) (hm : r+c+1 = s+a) (u : ℝ) :
    eA1 κ d (A.extendedGate S hS hb ht u).R * eB1 ι d (B.extendedGate S hS hc hr u).R =
      (A.tensorPencil B).atParameter u (pairDen (halfWidth a s) u 1:ℂ)⁻¹ := by
  have h₁ : halfWidth b t = halfWidth a s + 1/2 := by
    have he : (t:ℝ)+b = (s:ℝ)+a+1 := by exact_mod_cast hp
    rw [halfWidth,halfWidth]
    linear_combination he / 2
  have h₂ : halfWidth c r = halfWidth a s - 1/2 := by
    have he : (r:ℝ)+c+1 = (s:ℝ)+a := by exact_mod_cast hm
    rw [halfWidth,halfWidth]
    linear_combination he / 2
  rw [A.extendedGate_R, B.extendedGate_R, map_smul, map_smul, Cut.first_factor, Cut.last_factor,
    smul_mul_smul_comm, h₁, h₂, ← mul_inv, ← Complex.ofReal_mul, endpoint_denominator,
    tensorPencil, Pencil.atParameter_product, map_mul]

lemma endpoint_gate (R : RectangleModule ι d a s)
    (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) (u : ℝ) :
    (R.pairedAsGate ha₀ ha hs u 1 (by simp)).R =
      R.adjacentPencil.atParameter u (pairDen (halfWidth a s) u 1:ℂ)⁻¹ := by
  rw [adjacentPencil, Pencil.atParameter_product, ← R.adjacent_numerator ha₀ ha]
  rfl

end Kpz.Profile.Scatter.RectangleModule
