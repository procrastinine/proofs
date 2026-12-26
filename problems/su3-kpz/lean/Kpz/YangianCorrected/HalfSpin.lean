import Kpz.Yangian.LieScale
import Kpz.LaxFamily.WedgeAux
import Kpz.YangianCorrected.RotorSpin

/-!
# Generators of a doublet

The Pauli matrices divided by `√2` generate a doublet. Multiplied by
`√2`, the spin matrices of any size are generators with the same
structure constants, and the product of the two families is the matrix
`pauli`.
-/

noncomputable section
open Matrix Finset Complex Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Setting Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.HalfSpin
open Rotor Kpz.Yangian.Corrected.Symmetric
open Fundamental (flatten)

/-- The Pauli matrices. -/
def sigma : Fin 3 → Mat (Fin 2) := ![!![0,1;1,0],!![0,-I;I,0],!![1,0;0,-1]]

def basis (a : Fin 3) : Mat (Fin 2) := (2:ℂ)⁻¹ • sigma a

theorem isBasis : IsSuBasis basis where
  herm b := by
    ext i j
    fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [basis,sigma]
  trace_eq_zero b := by fin_cases b <;> simp [basis,sigma,Matrix.trace_fin_two]
  trace_mul b c := by
    fin_cases b <;> fin_cases c <;>
      simp [basis,sigma,Matrix.trace_fin_two] <;> ring_nf <;> norm_num
  span M hM ht := by
    have e : M = (2*(M 0 1).re) • basis 0+(-(2*(M 0 1).im)) • basis 1+(2*(M 0 0).re) • basis 2 := by
      have h₀ := congrFun (congrFun hM 0) 0
      have h₁ := congrFun (congrFun hM 1) 0
      rw [Matrix.trace_fin_two] at ht
      rw [conjTranspose_apply] at h₀ h₁
      ext i j
      apply Complex.ext
      all_goals
        have a₁ := congrArg Complex.re h₀
        have a₂ := congrArg Complex.im h₀
        have a₃ := congrArg Complex.re h₁
        have a₄ := congrArg Complex.im h₁
        have a₅ := congrArg Complex.re ht
        have a₆ := congrArg Complex.im ht
        simp at a₁ a₂ a₃ a₄ a₅ a₆
        fin_cases i <;> fin_cases j <;> simp [basis,sigma] <;> linarith
    rw [e]
    have h (b : Fin 3) (r : ℝ) : r • basis b ∈ Submodule.span ℝ (Set.range basis) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨b,rfl⟩)
    exact Submodule.add_mem _ (Submodule.add_mem _ (h 0 _) (h 1 _)) (h 2 _)

lemma two_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'

def algebra : LieAlg 3 := (suLieAlg isBasis le_rfl).scale (Real.sqrt 2) two_ne

/-- The Pauli matrices divided by `√2`. -/
def doublet : Rep algebra (Fin 2) := (suRep isBasis le_rfl).scale (Real.sqrt 2) two_ne

def setting : Setting 3 2 := fundSetting (suLieAlg isBasis le_rfl) (suRep isBasis le_rfl) le_rfl

theorem isDefining : IsDefiningSU setting := suRep_isDefiningRep isBasis le_rfl

/-- The spin matrices of size `s` multiplied by `√2`. -/
def register (s : ℕ) : Rep algebra (SymIdx 2 s) := (symAux setting isDefining s).scale (Real.sqrt 2) two_ne

theorem basis_spin (s : ℕ) (a : Fin 3) : (symRep 2 s).Q (basis a) = spin s a := by
  unfold GlRel.Q
  simp only [Fin.sum_univ_two]
  fin_cases a <;> simp [basis,sigma,spin,cartesian,axes,generators] <;> module

theorem register_letter (s : ℕ) (a : Fin 3) : (register s).T a = (Real.sqrt 2:ℂ) • spin s a := by
  rw [← basis_spin]
  rfl

theorem doublet_letter (a : Fin 3) : doublet.T a = (Real.sqrt 2:ℂ) • basis a := rfl

lemma sqrt_two : (Real.sqrt 2:ℂ)*Real.sqrt 2 = 2 := by
  rw [← ofReal_mul,Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The product of the generators of a spin and of a doublet. -/
theorem flatten_pauli (s : ℕ) : flatten (pauli (spin s)) =
    ∑ a, auxHom (SymIdx 2 s) (Fin 2) ((register s).T a)*siteHom _ _ (doublet.T a) := by
  have h (a : Fin 3) : auxHom (SymIdx 2 s) (Fin 2) ((register s).T a)*siteHom _ _ (doublet.T a) =
      auxHom (SymIdx 2 s) (Fin 2) (spin s a)*siteHom _ _ (sigma a) := by
    rw [register_letter,doublet_letter,basis,map_smul,map_smul,map_smul,smul_mul_smul_comm,mul_smul_comm,
      smul_smul,sqrt_two,mul_inv_cancel₀ two_ne_zero,one_smul]
  have hk (X : Mat (SymIdx 2 s)) (Y : Mat (Fin 2)) : auxHom _ _ X*siteHom _ _ Y = X ⊗ₖ Y := by
    rw [auxHom_apply,siteHom_apply,← Matrix.mul_kronecker_mul,mul_one,one_mul]
  simp only [h,hk]
  ext ⟨a,i⟩ ⟨b,j⟩
  change pauli (spin s) i j a b = _
  rw [Fin.sum_univ_three]
  simp only [Matrix.add_apply,Matrix.kronecker_apply]
  fin_cases i <;> fin_cases j <;> simp [pauli,sigma] <;> ring

end Kpz.Yangian.Corrected.HalfSpin
