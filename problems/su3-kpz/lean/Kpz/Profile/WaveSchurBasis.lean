module

public import Kpz.Profile.WaveSchurUnique
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Reading individual entries in a moving orthogonal basis

A splitting of a Hilbert space into two orthogonal copies of another
Hilbert space identifies its operators with two-by-two blocks. It lets us
extract the evolution of an individual block from a strong derivative.
-/

@[expose] public section

noncomputable section

open Filter Set Matrix
open scoped Topology

namespace Kpz.Profile.Schur

open ContinuousLinearMap (adjoint adjoint_adjoint adjoint_comp star_eq_adjoint)

/-- Two orthogonal isometric embeddings whose ranges span the whole space. -/
structure Splitting (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  axis : Fin 2 → (G →L[ℂ] H)
  projection : ∀ (i j : Fin 2) (v : G), adjoint (axis i) (axis j v) = if i = j then v else 0
  reconstruct : ∀ v : H, ∑ i, axis i (adjoint (axis i) v) = v

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Splitting
variable (e : Splitting G H)

lemma ext_op {X Y : Op H} (h : ∀ (i : Fin 2) (v : G), X (e.axis i v) = Y (e.axis i v)) :
    X = Y := by
  ext v
  rw [← e.reconstruct v, map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => h i _

def action (M : Blocks (Op G)) : Op H :=
  ∑ i, ∑ j, e.axis i ∘L M i j ∘L adjoint (e.axis j)

lemma action_axis (M : Blocks (Op G)) (k : Fin 2) (v : G) :
    e.action M (e.axis k v) = ∑ i, e.axis i (M i k v) := by
  fin_cases k <;> simp [action, e.projection]

lemma action_entry (M : Blocks (Op G)) (i k : Fin 2) (v : G) :
    adjoint (e.axis i) (e.action M (e.axis k v)) = M i k v := by
  fin_cases i <;> simp [action_axis, e.projection]

lemma action_star (M : Blocks (Op G)) : e.action (star M) = star (e.action M) := by
  rw [action,action,star_eq_adjoint,map_sum,Finset.sum_comm]
  simp only [Matrix.star_apply,star_eq_adjoint,map_sum,adjoint_comp,adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

lemma action_mul (M N : Blocks (Op G)) : e.action (M*N) = e.action M * e.action N := by
  apply e.ext_op
  intro k v
  simp only [mul_apply_eq_comp, action_axis, map_sum, Matrix.mul_apply, _root_.sum_apply]
  exact Finset.sum_comm

def block : Blocks (Op G) →⋆ₐ[ℝ] Op H where
  toFun := e.action
  map_one' := by
    apply e.ext_op
    intro i v
    fin_cases i <;> simp [action_axis]
  map_mul' := e.action_mul
  map_zero' := by
    apply e.ext_op
    intro i v
    simp [action_axis]
  map_add' := by
    intro M N
    apply e.ext_op
    intro i v
    simp [action_axis, Finset.sum_add_distrib]
  commutes' := by
    intro c
    apply e.ext_op
    intro i v
    fin_cases i <;> simp [action_axis, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.map_smul_of_tower]
  map_star' := e.action_star

theorem block_axis (M : Blocks (Op G)) (k : Fin 2) (v : G) :
    e.block M (e.axis k v) = ∑ i, e.axis i (M i k v) := e.action_axis M k v

theorem entry (M : Blocks (Op G)) (i k : Fin 2) (v : G) :
    adjoint (e.axis i) (e.block M (e.axis k v)) = M i k v := e.action_entry M i k v

theorem entry_deriv {M : ℝ → Blocks (Op G)} {X : ℝ → Op H} {M' : Blocks (Op G)}
    (hX : ∀ t, 0 ≤ t → X t = e.block (M t))
    {x : ℝ} (hx : 0 ≤ x) (hd : StrongDeriv X (e.block M') x) (i k : Fin 2) :
    StrongDeriv (fun t => M t i k) (M' i k) x := by
  intro v
  have h := ((adjoint (e.axis i)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt x
    (hd (e.axis k v))
  change HasDerivWithinAt (fun t => adjoint (e.axis i) (X t (e.axis k v)))
    (adjoint (e.axis i) (e.block M' (e.axis k v))) (Ici 0) x at h
  rw [entry] at h
  exact h.congr (fun t ht => by rw [hX t ht, entry]) (by rw [hX x hx, entry])

end Splitting
end Kpz.Profile.Schur
