module

public import Quench.Three.Characters.ModularSpace

/-!
# Projection onto a translation phase and extraction of the leading coefficient

Polynomial evaluation on the translation operator acts term by term
on any phase decomposition, without first assuming the individual
terms belong to the function space.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open FourPhase Polynomial

namespace Space

variable (B : Space) {F : B.V} {g : Index → ℂ → ℂ} {z a : ℂ}

theorem eval_T (p : ℂ[X]) (h : Split F.val g) (hz : 0 < z.im) :
    ((aeval B.T p) F).val z = ∑ i, p.eval (phases.z i) * g i z := by
  induction p using Polynomial.induction_on generalizing z with
  | C c =>
    rw [aeval_C,Module.algebraMap_end_apply]
    change c * F.val z = _
    simp only [h.value z hz,eval_C,mul_sum]
  | add p q hp hq =>
    rw [map_add,LinearMap.add_apply]
    change ((aeval B.T p) F).val z + ((aeval B.T q) F).val z = _
    simp only [hp hz,hq hz,eval_add,add_mul,sum_add_distrib]
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ X,map_mul,aeval_X,mul_apply_eq_comp,
      T_apply,ih (by simpa using hz : 0 < (z+1).im)]
    refine sum_congr rfl fun i _ => ?_
    simp only [eval_mul,eval_X,h.shift i z hz]
    ring

theorem eval_lead (p : ℂ[X]) (ha : Lead F.val a) :
    Lead ((aeval B.T p) F).val (p.eval (phases.z 0)*a) := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [aeval_C,Module.algebraMap_end_apply,eval_C]
    exact ha.mul c
  | add p q hp hq =>
    rw [map_add,LinearMap.add_apply,eval_add,add_mul]
    exact hp.add hq
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ X,map_mul,aeval_X,mul_apply_eq_comp,eval_mul,
      eval_X,mul_assoc]
    exact ih.shift

theorem quartic : aeval B.T phases.polynomial = 0 := by
  apply LinearMap.ext
  intro F
  apply B.ext
  intro z hz
  obtain ⟨g,hg⟩ := (B.reg F).split
  rw [B.eval_T _ hg hz]
  change _ = 0
  apply sum_eq_zero
  intro i _
  rw [Phases.polynomial,eval_prod,prod_eq_zero (mem_univ i)
    (by rw [eval_sub,eval_X,eval_C,sub_self]),zero_mul]

theorem relations : Relations phases B.S B.T := ⟨B.square,B.cube,B.quartic⟩

theorem projected (h : Split F.val g) (i : Index) (hz : 0 < z.im) :
    (phases.projector B.T i F).val z = g i z := by
  rw [Phases.projector,B.eval_T _ h hz,sum_eq_single i]
  · rw [Lagrange.eval_basis_self phases.inj.injOn (mem_univ i),one_mul]
  · intro j hj hji
    rw [Lagrange.eval_basis_of_ne hji.symm hj,zero_mul]
  simp

theorem leading (ha : Lead F.val a) : Lead (phases.projector B.T 0 F).val a := by
  have h := B.eval_lead (Lagrange.basis univ phases.z 0) ha
  rw [Lagrange.eval_basis_self phases.inj.injOn (mem_univ 0),one_mul] at h
  exact h

end Space

end Quench.Potts.Three.Modular
end
