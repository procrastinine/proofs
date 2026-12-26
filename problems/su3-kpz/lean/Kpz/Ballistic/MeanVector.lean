import Kpz.Ballistic.Generators

/-!
# Symmetry of the auxiliary Gibbs mean

The mean spin commutes with every generator commuting with the field.
Perturbing the field along a central direction preserves this symmetry,
so one can test any component of the response with a central charge.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

variable {N d m : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {D : Rep 𝔤 (Fin m)} {p q : Fin N → ℝ}

namespace Gaps

variable {α : Type} [Fintype α] [DecidableEq α] (D : Generators 𝔤 α)

def polarization (p : Fin N → ℝ) : Fin N → ℝ := fun b => (gibbs (-D.act p) 1 (D.T b)).re

lemma polarization_coe (p : Fin N → ℝ) (b : Fin N) :
    (polarization D p b:ℂ) = gibbs (-D.act p) 1 (D.T b) := by
  apply Complex.conj_eq_iff_re.mp
  rw [gibbs_star _ _ _ (by simp [D.act_herm]),D.herm]

lemma polarization_eval (p v : Fin N → ℝ) :
    ((v ⬝ᵥ polarization D p : ℝ):ℂ) = gibbs (-D.act p) 1 (D.act v) := by
  simp only [dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,polarization_coe,Generators.act,combination,
    gibbs_sum,gibbs_smul]

lemma polarization_dot (p v : Fin N → ℝ) :
    v ⬝ᵥ polarization D p = (gibbs (-D.act p) 1 (D.act v)).re := by
  rw [← polarization_eval,Complex.ofReal_re]

lemma polarization_center (p : Fin N → ℝ) : polarization D p ∈ Drude.center 𝔤 p := by
  refine Drude.mem_center.mpr fun a ha => ?_
  have hc := (D.commute (mem_centralizer.mp ha)).neg_left
  have hz (v : Fin N → ℝ) : lieBracket 𝔤 a v ⬝ᵥ polarization D p = 0 := by
    have h := congrArg (gibbs (-(D.act p)) 1) (show D.act a * D.act v - D.act v * D.act a = Complex.I • D.act (lieBracket 𝔤 a v) from D.bracket a v)
    rw [gibbs_sub,gibbs_cycle _ _ _ _ hc,sub_self,gibbs_smul,← polarization_eval] at h
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left Complex.I_ne_zero)
  have he := hz (lieBracket 𝔤 a (polarization D p))
  rwa [lieBracket_skew,neg_eq_zero,dotProduct_self_eq_zero] at he

lemma polarization_vary (hq : q ∈ Drude.center 𝔤 p) (t : ℝ) :
    polarization D (p + t • q) ∈ Drude.center 𝔤 p := by
  refine Drude.mem_center.mpr fun a ha =>
    Drude.mem_center.mp (polarization_center D _) a (mem_centralizer.mpr ?_)
  rw [lieBracket_anti,lieBracket_add,lieBracket_smul,
    Drude.mem_center.mp hq _ ha,Drude.mem_center.mp (Drude.field_mem 𝔤 p) _ ha]
  simp

lemma component (U : Submodule ℝ (Fin N → ℝ)) (b : Fin N) :
    ∃ v ∈ U, ∀ w ∈ U, v ⬝ᵥ w = w b := by
  obtain ⟨r,u,hu,_,he⟩ := orthonormal_family U
  refine ⟨∑ i, u i b • u i,Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hu i)),
    fun w hw => ?_⟩
  conv_rhs => rw [he w hw]
  simp only [sum_dotProduct,smul_dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ => by rw [dotProduct_comm,mul_comm]

end Gaps

end Kpz.Ballistic
