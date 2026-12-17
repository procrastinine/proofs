import Kpz.ThermalState.FusionTop

/-!
# A radial solution for the fundamental source
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


/-- The two nearby radii whose residues give the seed Green function. -/
def kernel (k : ℤ) : Atoms :=
  (k:ℂ)⁻¹ • ((((k-1:ℤ):ℂ)⁻¹ • atom (k-1)) - (((k+1:ℤ):ℂ)⁻¹ • atom (k+1)))

lemma Z_atom (k : ℤ) : Z (atom k) = atom (k+1) + atom (k-1) :=
  Z_single k 1

lemma kernel_supported {k : ℤ} (hk : 2 ≤ k) : Supported (kernel k) 1 :=
  (((Supported.atom (by omega : 1 ≤ k-1)).smul _).sub
    ((Supported.atom (by omega : 1 ≤ k+1)).smul _)).smul _

theorem kernel_relation {k : ℤ} (hk : 2 ≤ k) :
    (k:ℂ) • Z (kernel k) - (k-2:ℂ) • kernel (k-1) -
      (k+2:ℂ) • kernel (k+1) = if k = 2 then atom 0 else 0 := by
  simp only [kernel,map_smul,map_sub,Z_atom]
  simp only [sub_add_cancel,add_sub_cancel_right,show k-1-1=k-2 by omega,
    show k+1+1=k+2 by omega]
  ext j
  simp only [Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul]
  by_cases h : k = 2
  · subst k
    norm_num
    ring
  rw [ite_eq_right h,Finsupp.zero_apply]
  have h₀ : (k:ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have h₁ : (k:ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show k ≠ 1 by omega))
  have h₂ : (k:ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have h₃ : (k:ℂ) + 1 ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
  have h₄ : (k:ℂ) + 2 ≠ 0 := by exact_mod_cast (show k+2 ≠ 0 by omega)
  push_cast
  field_simp
  ring

end Kpz.ThermalState.Fusion
