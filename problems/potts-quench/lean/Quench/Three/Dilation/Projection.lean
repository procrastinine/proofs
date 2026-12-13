module

public import Quench.Three.Characters.CentralTranslation
public import Quench.Three.Dilation.Action

/-!
# Dilation equations for the translation components

In the span of translated sections the quartic relation can be
verified on the sections themselves. The central polynomial then
annihilates the projection onto each translation phase.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open Complex FourPhase Polynomial
open scoped Real

namespace Equations

variable (H : Equations) (a : ℂ) (w : Temp) (r : ℂ) (z : Temp)

theorem T_apply (f : H.V) (r : ℂ) (z : Temp) :
    (H.T f).val r z = f.val r (advance z) := rfl

theorem eval_T (p : ℂ[X]) :
    ((aeval H.T p) (H.word a w)).val r z =
      ∑ i, p.eval (Modular.phases.z i) * H.part i (r+a) z w := by
  induction p using Polynomial.induction_on generalizing z with
  | C c =>
    rw [aeval_C,Module.algebraMap_end_apply]
    change c * H.F (r+a) z w = _
    simp only [H.full,eval_C,mul_sum]
  | add p q hp hq =>
    rw [map_add,LinearMap.add_apply]
    change ((aeval H.T p) (H.word a w)).val r z + ((aeval H.T q) (H.word a w)).val r z = _
    simp only [hp,hq,eval_add,add_mul,sum_add_distrib]
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ X,map_mul,aeval_X,mul_apply_eq_comp,H.T_apply,ih]
    refine sum_congr rfl fun i _ => ?_
    simp only [eval_mul,eval_X,H.along]
    ring

theorem quartic : aeval H.T Modular.phases.polynomial = 0 := by
  apply LinearMap.ext
  rintro ⟨f,hf⟩
  let A := aeval H.T Modular.phases.polynomial
  change A ⟨f,hf⟩ = 0
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,w,rfl⟩ := hx
    apply Subtype.ext
    funext r z
    change (aeval H.T Modular.phases.polynomial (H.word a w)).val r z = 0
    rw [H.eval_T]
    apply sum_eq_zero
    intro i _
    rw [Phases.polynomial,eval_prod,prod_eq_zero (mem_univ i)
      (by rw [eval_sub,eval_X,eval_C,sub_self]),zero_mul]
  | zero => exact map_zero A
  | add x y hx hy ih ih' =>
    change A ((⟨x,hx⟩:H.V) + ⟨y,hy⟩) = 0
    rw [map_add,ih,ih',add_zero]
  | smul c x hx ih =>
    change A (c • (⟨x,hx⟩:H.V)) = 0
    rw [map_smul,ih,smul_zero]

theorem projected (i : Index) :
    (Modular.phases.projector H.T i (H.word a w)).val r z = H.part i (r+a) z w := by
  rw [Phases.projector,H.eval_T,sum_eq_single i]
  · rw [Lagrange.eval_basis_self Modular.phases.inj.injOn (mem_univ i),one_mul]
  · intro j hj hji
    rw [Lagrange.eval_basis_of_ne hji.symm hj,zero_mul]
  simp

theorem Z_squared (f : H.V) :
    ((H.Z^2) f).val r z = f.val (r-π/2*I) z := by
  rw [sq]
  change f.val (r-π/4*I-π/4*I) z = _
  apply congrArg fun b => f.val b z
  ring

theorem steps (bs : List ℝ) (A : Module.End ℂ H.V) (f : H.V) :
    (Central.steps H.Z (bs.map (fun b : ℝ => exp (-(b:ℂ)*π/2*I))) A f).val r z =
      shifts bs (fun b => (A f).val b z) r := by
  induction bs generalizing r with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,Central.steps_cons,LinearMap.sub_apply,mul_apply_eq_comp,
      LinearMap.smul_apply,shifts_cons,shift]
    simp only [Submodule.coe_sub,Pi.sub_apply,H.Z_squared,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_eq_mul,ih]

theorem annihilated {i j k l : Index} (hi : Four i j k l) {bs : List ℝ}
    (hbs : Central.roots Modular.phases i j k l = bs.map (fun b : ℝ => exp (-(b:ℂ)*π/2*I))) :
    shifts bs (fun b => H.part i b z w) = 0 := by
  have he := Central.translation (A := Module.End ℂ H.V) (Q := Modular.phases)
    (S := H.S) (T := H.T) (Z := H.Z) H.square H.quartic H.cube H.ZS H.ZT hi
  rw [hbs] at he
  funext r
  have ht := H.steps r z bs (Modular.phases.projector H.T i) (H.word 0 w)
  simp only [he,H.projected,add_zero] at ht
  exact ht.symm

end Equations

end Quench.Potts.Three.Magnetic.Dilation
