module

public import Squeezing.WaveQuantumSpinBasis

@[expose] public section

/-!
# Bounded operators in the occupation number basis
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open scoped InnerProductSpace ENNReal
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {e : HilbertBasis (Config ι) ℂ E}
variable {A B : Observable ι ℂ} {X Y : E →L[ℂ] E} {K : ℝ}

theorem coeff_limited (e : HilbertBasis (Config ι) ℂ E) (v : E) :
    Limited (coeff e v) ‖v‖ := fun _ => e.orthonormal.sum_inner_products_le _

theorem coeff_injective (e : HilbertBasis (Config ι) ℂ E) : Function.Injective (coeff e) := by
  intro u v huv
  apply e.repr.injective
  ext m
  rw [e.repr_apply_apply,e.repr_apply_apply]
  exact congrFun huv m

theorem norm_of_limited {v : E} (hk : 0 ≤ K) (h : Limited (coeff e v) K) : ‖v‖ ≤ K := by
  rw [←e.repr.norm_map v]
  apply lp.norm_le_of_forall_sum_le (by norm_num) hk
  intro S
  simp only [e.repr_apply_apply,ENNReal.toReal_ofNat,Real.rpow_two]
  exact h S

theorem synthesize (e : HilbertBasis (Config ι) ℂ E) {v : Config ι → ℂ}
    (h : Limited v K) : ∃ u, coeff e u = v := by
  have h' : Memℓp v 2 := by
    apply memℓp_gen' (C:=K^2)
    intro S
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    exact h S
  let u : lp (fun _ : Config ι => ℂ) 2 := ⟨v,h'⟩
  exact ⟨e.repr.symm u,funext fun m => by
    rw [coeff,←e.repr_apply_apply,e.repr.apply_symm_apply]⟩

def Realizes (e : HilbertBasis (Config ι) ℂ E) (A : Observable ι ℂ) (X : E →L[ℂ] E) : Prop :=
  ∀ v, coeff e (X v) = A (coeff e v)

theorem realize (e : HilbertBasis (Config ι) ℂ E) (A : Observable ι ℂ) (hk : 0 ≤ K)
    (h : ∀ v, Limited (A (coeff e v)) (K*‖v‖)) :
    ∃ X, Realizes e A X ∧ ‖X‖ ≤ K := by
  choose f hf using fun v => synthesize e (h v)
  let F : E →ₗ[ℂ] E :=
    { toFun := f
      map_add' := by
        intro u v
        apply coeff_injective e
        rw [hf]
        have he (x y : E) : coeff e (x+y) = coeff e x + coeff e y :=
          funext fun _ => inner_add_right _ _ _
        rw [he,he,map_add,hf,hf]
      map_smul' := by
        intro z v
        apply coeff_injective e
        rw [hf,RingHom.id_apply]
        have he (x : E) : coeff e (z • x) = z • coeff e x :=
          funext fun _ => inner_smul_right _ _ _
        rw [he,he,map_smul,hf] }
  have hn (v : E) : ‖F v‖ ≤ K*‖v‖ := by
    apply norm_of_limited (e:=e) (by positivity)
    change Limited (coeff e (f v)) _
    rw [hf]
    exact h v
  exact ⟨F.mkContinuous K hn,hf,ContinuousLinearMap.opNorm_le_bound _ hk hn⟩

theorem Realizes.coeff_apply (h : Realizes e A X) (v : E) (m : Config ι) :
    coeff e (X v) m = A (coeff e v) m := congrFun (h v) _

theorem Realizes.unique (h : Realizes e A X) (h' : Realizes e A Y) : X = Y :=
  ContinuousLinearMap.ext fun v => coeff_injective e ((h v).trans (h' v).symm)

theorem Realizes.add (h : Realizes e A X) (h' : Realizes e B Y) : Realizes e (A+B) (X+Y) := by
  intro v
  funext m
  rw [add_apply,LinearMap.add_apply,Pi.add_apply,←h,←h']
  exact inner_add_right _ _ _

theorem Realizes.sub (h : Realizes e A X) (h' : Realizes e B Y) : Realizes e (A-B) (X-Y) := by
  intro v
  funext m
  rw [sub_apply,LinearMap.sub_apply,Pi.sub_apply,←h,←h']
  exact inner_sub_right _ _ _

theorem Realizes.smul (h : Realizes e A X) (z : ℂ) : Realizes e (z • A) (z • X) := by
  intro v
  funext m
  rw [smul_apply,LinearMap.smul_apply,Pi.smul_apply,←h]
  exact inner_smul_right _ _ _

theorem Realizes.mul (h : Realizes e A X) (h' : Realizes e B Y) : Realizes e (A*B) (X*Y) := by
  intro v
  rw [mul_apply_eq_comp,mul_apply_eq_comp,h,h']

theorem Realizes.bracket (h : Realizes e A X) (h' : Realizes e B Y) :
    Realizes e (bracket A B) (bracket X Y) := (h.mul h').sub (h'.mul h)

theorem coeff_basis [DecidableEq (Config ι)] (e : HilbertBasis (Config ι) ℂ E) (m n : Config ι) :
    coeff e (e m) n = if n=m then 1 else 0 :=
  (orthonormal_iff_ite.mp e.orthonormal _ _)

variable [CompleteSpace E]

theorem basis_ext (e : HilbertBasis (Config ι) ℂ E)
    (h : ∀ m, X (e m) = Y (e m)) : X=Y := by
  apply star_injective
  apply ContinuousLinearMap.ext
  intro v
  apply coeff_injective e
  funext m
  simp only [coeff,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,h]

theorem star_eq (e : HilbertBasis (Config ι) ℂ E)
    (h : ∀ m n, coeff e (X (e m)) n = star (coeff e (Y (e n)) m)) : star X = Y := by
  apply basis_ext e
  intro n
  apply coeff_injective e
  funext m
  rw [coeff,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ←inner_conj_symm]
  exact (congrArg star (h m n)).trans (star_star _)

end Spin
end Squeezing.WaveQuantum
