import Kpz.EasyAxis.Lax
import Kpz.Fibre.Measures
import Kpz.Yangian.Reflected

/-!
# The charge and the current of the XXZ chain

The charge is `q = σ^z/2`, with `χ = 1/4`. The current is `j = 2i(σ⁺⊗σ⁻ - σ⁻⊗σ⁺)`, and the current
measures have the total mass `ι = 8` (xxz:lem:setting).
-/

noncomputable section

open Matrix Finset
open scoped Kronecker

namespace Kpz.EasyAxis

open Kpz.CurrentBound Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting

lemma charge_herm : chargeᴴ = charge := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [charge]

lemma charge_trace : trace charge = 0 := by
  simp [charge, Matrix.trace, Fin.sum_univ_two]

lemma charge_ne_zero : charge ≠ 0 := fun h => by
  have := congrFun (congrFun h 0) 0
  norm_num [charge] at this

lemma chi_charge : chi charge = 1 / 4 := by
  unfold chi charge
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  norm_num

variable (η : ℝ)

lemma bond_conserves : (bond η).Conserves charge := by
  change toCfg (bondM η) * (loc 0 charge + loc 1 charge)
    = (loc 0 charge + loc 1 charge) * toCfg (bondM η)
  rw [← toCfg_kron_one, ← toCfg_one_kron, ← toCfg_add, ← toCfg_mul, ← toCfg_mul]
  congr 1
  ext ⟨a, c⟩ ⟨b, e⟩
  fin_cases a <;> fin_cases c <;> fin_cases b <;> fin_cases e <;>
    simp [bondM, charge, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply] <;> ring

lemma bond_reflection : rv (bond η).h = (bond η).h := by
  change rv (toCfg (bondM η)) = toCfg (bondM η)
  rw [Kpz.Yangian.rv_toCfg]
  congr 1
  ext ⟨a, c⟩ ⟨b, e⟩
  fin_cases a <;> fin_cases c <;> fin_cases b <;> fin_cases e <;>
    simp [bondM, Kpz.Yangian.flip]

/-- The current on two sites. -/
def currentM : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (2 * Complex.I) • (!![0, 1; 0, 0] ⊗ₖ !![0, 0; 1, 0] - !![0, 0; 1, 0] ⊗ₖ !![0, 1; 0, 0])

lemma bond_current : (bond η).jcur2 charge = toCfg currentM := by
  unfold Bond.jcur2
  change Complex.I • (toCfg (bondM η) * loc 1 charge - loc 1 charge * toCfg (bondM η)) = _
  rw [← toCfg_one_kron, ← toCfg_mul, ← toCfg_mul, ← toCfg_sub, ← toCfg_smul]
  congr 1
  ext ⟨a, c⟩ ⟨b, e⟩
  fin_cases a <;> fin_cases c <;> fin_cases b <;> fin_cases e <;>
    simp [bondM, charge, currentM, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply] <;> ring

/-- `ι = 8`. -/
theorem bond_iota : (bond η).iota charge = 8 := by
  unfold Bond.iota Bond.jsq Bond.jv
  rw [chi_charge, norm_emb, nrmA_eq, div_pow, Real.sq_sqrt (by positivity), hn_sq, bond_current,
    toCfg_conjTranspose, ← toCfg_mul, trace_toCfg]
  simp [currentM, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

end Kpz.EasyAxis
