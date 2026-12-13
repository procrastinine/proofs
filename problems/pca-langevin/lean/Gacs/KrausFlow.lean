import Gacs.PositiveFlow

/-!
# Positivity of a finite-dimensional master equation

A sum of maps `ρ ↦ B ρ B*` plus `ρ ↦ A ρ + ρ A*` generates a positive
evolution. The rank-one calculation works directly on matrix entries.
-/

open Finset
open scoped ComplexConjugate

noncomputable section

namespace Gacs.Readout

variable {X Y J : Type*} [Fintype X] [DecidableEq X]

def outer (u v : Vec X) : Vec (X × X) := fun p => u p.1 * conj (v p.2)

def projector (u : Vec X) := outer u u

omit [Fintype X] in
@[simp] theorem outer_atom (x y : X) :
    outer (atom x) (atom y) = atom (x,y) := by
  funext ⟨i,j⟩
  by_cases hi : i = x <;> by_cases hj : j = y <;>
    simp [outer,atom,hi,hj]

def sandwich (L R : Op X) : Op (X × X) :=
  columns fun p => outer (L (atom p.1)) (R (atom p.2))

theorem sandwich_outer (L R : Op X) (u v : Vec X) :
    sandwich L R (outer u v) = outer (L u) (R v) := by
  funext ⟨x,y⟩
  change (∑ p : X × X, outer u v p • outer (L (atom p.1)) (R (atom p.2))) (x,y) =
    L u x * conj (R v y)
  conv => rhs; rw [← atom_decomp u,← atom_decomp v, map_sum, map_sum]
  simp only [Vec,outer,Fintype.sum_prod_type,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,map_sum,
    map_mul,sum_mul,mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

variable [Fintype J]

def master (A : Op X) (B : J → Op X) : Op (X × X) :=
  sandwich A LinearMap.id + sandwich LinearMap.id A + ∑ j, sandwich (B j) (B j)

theorem master_projector (A : Op X) (B : J → Op X) (v : Vec X) :
    master A B (projector v) = outer (A v) v + outer v (A v) +
      ∑ j, projector (B j v) := by
  simp only [master,projector,LinearMap.add_apply,LinearMap.sum_apply,sandwich_outer,
    LinearMap.id_apply]

omit [Fintype X] [DecidableEq X] in
theorem square_expand (v w : Vec X) {d : ℝ} (hd : 0 < d) :
    outer w v + outer v w + d • projector w + d⁻¹ • projector v =
      d⁻¹ • projector (v + d • w) := by
  funext ⟨x,y⟩
  simp only [outer,projector,Pi.smul_apply,Pi.add_apply, Complex.real_smul,
    map_add,map_mul,Complex.conj_ofReal,Complex.ofReal_inv]
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  ring

theorem positive_master (A : Op X) (B : J → Op X) {c t : ℝ} (ht : 0 ≤ t)
    (f : Vec (X × X) →ₗ[ℝ] ℝ) (hf : Test projector f) (v : Vec X) :
    0 ≤ f (evolution (master A B - c • LinearMap.id) (projector v) t) := by
  apply positive_evolution _ (sandwich A A) projector _ ht f hf v
  intro d hd
  refine ⟨c+d⁻¹,?_⟩
  intro g hg u
  simp only [add_apply, realMap_apply, smul_apply, one_apply_eq_self,
    LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply, master_projector,add_smul]
  have he : (outer (A u) u + outer u (A u) + ∑ j, projector (B j u)) -
        c • projector u + d • sandwich A A (projector u) + (c • projector u + d⁻¹ • projector u) =
        d⁻¹ • projector (u + d • A u) + ∑ j, projector (B j u) := by
    rw [show sandwich A A (projector u) = projector (A u) from sandwich_outer ..,
      ← square_expand _ _ hd]
    abel
  rw [he,map_add,map_smul,smul_eq_mul,map_sum]
  exact add_nonneg (mul_nonneg (by positivity) (hg _)) (sum_nonneg fun j _ => hg _)

end Gacs.Readout
