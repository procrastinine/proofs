import Kpz.YangianCorrected.CombinedSlots
import Kpz.YangianCorrected.RegisterSpin

/-!
# Spin and local corrections in the logarithm of the fused matrix

The small parameter is the ratio of register size to rapidity.
The second logarithm used here is twice the quadratic coefficient.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric

open Fundamental
variable {α : Type} [Fintype α] [DecidableEq α]
variable {s : ℕ} {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}

open PowerSeries Complex Conjugation

theorem combined_spin (Q : Cartesian (Mat α)) (s : ℕ) :
    (register α s).combined (reduce α s) (Cartesian.basis Q) =
      (4:ℂ) • ∑ i, spin s i ⊗ₖ Q i := by
  rw [combined_matrix,Fin.sum_univ_three]
  ext ⟨a,x⟩ ⟨b,y⟩
  simp [spin,cartesian,axes,generators,symRep_g,Cartesian.basis,
    two_mul,smul_eq_mul]
  ring

theorem combined_smul (q : Triple (Mat α)) (s : ℕ) (c : ℂ) :
    (register α s).combined (reduce α s) (c • q) =
      c • (register α s).combined (reduce α s) q := by
  have hq : symbol (c • q) = c • symbol q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symbol,two_mul,mul_add]
  simp only [Slots.combined,hq,map_smul,← Finset.smul_sum]

theorem normalized_level (Z : Cartesian (Mat α)) :
    -Cartesian.double Z = (2*I) • Cartesian.basis Z := by
  rw [Cartesian.double,Cartesian.level]
  module

theorem spin_log (Q Z : Cartesian (Mat α))
    (hm : Solution (Cartesian.basis Q) (-Cartesian.double Z) M)
    (hv : Cartesian.Vector Q Z) (hs : 0 < s) :
    coeff 0 (formal M s) = 1 ∧
    coeff 1 (formal M s) = (2*I/s) • (∑ i, spin s i ⊗ₖ Q i) ∧
    secondLog (formal M s) = (4*I/(s:ℂ)^2) • (∑ i, spin s i ⊗ₖ Z i) := by
  rw [formal_eq]
  have he := Slots.projected_symbol (projects α s) (corner α s) hs hm
    (by rw [normalized_level]; exact hv.basis_cov.smul _)
  rw [normalized_level,combined_smul,combined_spin,combined_spin,smul_smul,smul_smul,
    smul_smul] at he
  have h₁ : -lead s * 4 = 2*I/s := by
    rw [lead,_root_.mul_inv_rev,Complex.inv_I]
    ring
  have h₂ : -(lead s ^ 2 * 2) * (2*I) * 4 = 4*I/(s:ℂ)^2 := by
    rw [lead,_root_.mul_inv_rev,Complex.inv_I]
    ring_nf
    rw [show I^3 = -I by rw [pow_succ,Complex.I_sq,neg_one_mul]]
    ring
  rw [h₁,h₂] at he
  exact he

end Kpz.Yangian.Corrected.Symmetric
