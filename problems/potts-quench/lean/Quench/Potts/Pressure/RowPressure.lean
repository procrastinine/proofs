module

public import Quench.Potts.RowDifferential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Pressure compared with the ground energy

The comparison holds along every positive real weight. Its first-order
coefficient is exact and its quadratic cost is proportional to the size.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Vacuum

open Matrix Real Set

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
variable [Nonempty C] {s : Equiv.Perm J} (Ω : Vacuum s C) {r : ℝ}
local notation "RM" => Matrix (J → C) (J → C) ℝ

omit [Nonempty C] in
theorem growth_slope (r : ℝ) :
    HasDerivAt Ω.growth (Ω.value (rowSlope s r)) r := by
  suffices h : HasDerivAt (fun t => Ω.x ⬝ᵥ (T s t *ᵥ Ω.x))
      (Ω.x ⬝ᵥ (rowSlope s r *ᵥ Ω.x)) r from h.div_const _
  exact HasDerivAt.fun_sum (u := univ) fun i _ =>
    (HasDerivAt.fun_sum (u := univ) fun j _ =>
      (T_slope s i j r).mul_const (Ω.x j)).const_mul (Ω.x i)

theorem value_mono {M N : RM} (h : ∀ i j, M i j ≤ N i j) : Ω.value M ≤ Ω.value N := by
  unfold value
  apply div_le_div_of_nonneg_right _ Ω.norm_pos.le
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Ω.pos i).le
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h i j) (Ω.pos j).le

theorem slope_upper (hr : 0 < r) :
    Ω.value (rowSlope s r) ≤
         (1 + q C*r) * Ω.value (G s) * Ω.growth r := by
  let D : RM := (1+q C*r) • (G s * T s r)
  have he : D *ᵥ Ω.x = ((1 + q C*r) * Ω.value (G s) * Ω.growth r) • Ω.x := by
    dsimp only [D]
    rw [smul_mulVec, ← mulVec_mulVec, Ω.right hr.le, mulVec_smul, Ω.generator,
      smul_smul, smul_smul]
    ring_nf
  rw [← Ω.of_eigen he]
  exact Ω.value_mono (fun i j => slope_bound s i j hr)

theorem growth_positive (hr : 0 ≤ r) : 0 < Ω.growth r := by
  rcases hr.eq_or_lt with h|h
  · rw [← h, Ω.growth_zero]; norm_num
  · exact Ω.growth_pos h

/-- Pressure cost before changing to angle coordinates. -/
def cost (C : Type*) [Fintype C] (r : ℝ) := r + q C * r^2 / 2

omit [DecidableEq C] [Nonempty C] in
theorem cost_slope (r : ℝ) : HasDerivAt (cost C) (1+q C*r) r := by
  have h := hasDerivAt_id' r
  convert h.add ((((h.pow 2).const_mul (q C))).div_const 2) using 1
  · rfl
  · ring

theorem log_growth (hr : 0 ≤ r) :
    log (Ω.growth r) ≤ cost C r * (2 * Fintype.card J - Ω.energy) := by
  let f (x : ℝ) := log (Ω.growth x) - cost C x * Ω.value (G s)
  let f' (x : ℝ) := Ω.value (rowSlope s x) / Ω.growth x - (1 + q C*x)*Ω.value (G s)
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f (f' x) x :=
    ((Ω.growth_slope x).log (Ω.growth_positive hx).ne').sub
      ((cost_slope (C := C) x).mul_const (Ω.value (G s)))
  have hm : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro x hx
    rw [(hd x (le_of_lt hx)).deriv]
    exact sub_nonpos.mpr ((div_le_iff₀ (Ω.growth_pos hx)).mpr (Ω.slope_upper hx))
  have h := hm (mem_Ici.mpr (le_refl 0)) hr hr
  simpa [f, cost, Ω.growth_zero, energy] using h

end Quench.Potts.Vacuum
end
