import Kpz.ThermalState.FusionDerivatives

/-!
# The fundamental rational function and its poles
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


def poleProduct (k : ℤ) (z : ℂ) := (z+tip*k)*(z-tip*k)

lemma poleProduct_eq (k : ℤ) (z : ℂ) :
    poleProduct k z = z^2+(k:ℂ)^2/4 := by
  unfold poleProduct tip
  linear_combination (-(k:ℂ)^2/4)*Complex.I_sq

lemma read_atom_product {k : ℤ} {z : ℂ} (h : poleProduct k z ≠ 0) :
    read z (atom k) = (k:ℂ)/poleProduct k z := by
  have he := (mul_ne_zero_iff.mp h)
  rw [read_atom,pairPhase,phaseDerivative,phaseDerivative]
  push_cast
  rw [show Complex.I*((k:ℂ)/2) = tip*k by unfold tip;ring,
    show z + Complex.I*(-((k:ℂ)/2)) = z-tip*k by unfold tip;ring]
  unfold poleProduct
  field_simp [he.1,he.2]
  unfold tip
  linear_combination -(k:ℂ)*Complex.I_sq

lemma read_kernel {k : ℤ} {z : ℂ} (hk : 2 ≤ k)
    (h₁ : poleProduct (k-1) z ≠ 0) (h₂ : poleProduct (k+1) z ≠ 0) :
    read z (kernel k) = (poleProduct (k-1) z)⁻¹ * (poleProduct (k+1) z)⁻¹ := by
  have hm : poleProduct (k+1) z - poleProduct (k-1) z = (k:ℂ) := by
    rw [poleProduct_eq,poleProduct_eq];push_cast;ring
  have hn : (k:ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hl : ((k-1:ℤ):ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hr : ((k+1:ℤ):ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  rw [kernel,map_smul,map_sub,map_smul,map_smul,read_atom_product h₁,read_atom_product h₂]
  simp only [smul_eq_mul]
  field_simp
  linear_combination hm

lemma poleProduct_real {k : ℤ} (hk : 0 < k) (u : ℝ) : poleProduct k u ≠ 0 := by
  rw [poleProduct_eq]
  exact_mod_cast (show u^2+(k:ℝ)^2/4 ≠ 0 by positivity)

lemma view_seed (a : Jet.Plane d) (n : ℕ) {z : ℂ}
    (hl : poleProduct (axis n a-1) z ≠ 0) (hr : poleProduct (axis n a+1) z ≠ 0) :
    view (seed d) a n z = (size d n:ℂ)/d *
      ((poleProduct (axis n a-1) z)⁻¹ * (poleProduct (axis n a+1) z)⁻¹) := by
  rw [view,seed,map_smul,smul_eq_mul,read_kernel (by unfold axis;omega) hl hr]

lemma view_seed_real (a : Jet.Plane d) (n : ℕ) (u : ℝ) :
    view (seed d) a n u = (size d n:ℂ)/d *
      ((poleProduct (axis n a-1) u)⁻¹ * (poleProduct (axis n a+1) u)⁻¹) :=
  view_seed a n (poleProduct_real (by unfold axis;omega) _) (poleProduct_real (by unfold axis;omega) _)

end Kpz.ThermalState.Fusion
