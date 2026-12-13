module

public import Quench.FK.Region
public import Quench.FK.PartitionCov

/-!
# From connection probabilities to single-edge marginals

At a specified edge the open probability is an affine function of the
connection probability between its endpoints, with slope at most one.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Model

variable {V E : Type*} {r s : Setoid V} {A : Finset E} {e : E} (P : Model V E)

theorem prob_wired (T : Finset E) {a : V × V} (h : r a.1 a.2) :
    P.prob r T a = 1 := by
  rw [prob,← P.mean_const _ _ 1]
  refine P.mean_congr _ _ fun ω _ => ?_
  have h' : (r ⊔ links P.ends ω) a.1 a.2 := (show r ≤ r ⊔ links P.ends ω from le_sup_left) h
  simp only [connect,linked,ite_eq_left h']

variable [Finite V] [DecidableEq E]

theorem edge_relation (r : Setoid V) (he : e ∈ A) :
    P.q * (1+P.odds e) * P.mean r A (occupied e) =
      P.odds e * (1+(P.q-1)*P.prob r A (P.ends e)) := by
  have h₀ : e ∉ A.erase e := notMem_erase _ _
  have h₁ : (r ⊔ wire (P.ends e)) (P.ends e).1 (P.ends e).2 := wire_le.mp le_sup_right
  rw [← insert_erase he,P.edge_marginal _ _ _ h₀,P.prob_insert h₀,P.prob_wired _ h₁]
  have h := P.chance_eq r (A.erase e) e
  rw [factor] at h
  linear_combination h

theorem edge_difference (r s : Setoid V) (he : e ∈ A) :
    |P.mean r A (occupied e) - P.mean s A (occupied e)| ≤
      |P.prob r A (P.ends e) - P.prob s A (P.ends e)| := by
  have hp := P.nonneg e
  have hq := P.q_pos
  have he' : P.odds e * (P.q-1) ≤ P.q * (1+P.odds e) := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < P.q * (1+P.odds e) by positivity)
  rw [← abs_of_nonneg (show 0 ≤ P.q * (1+P.odds e) by positivity),← abs_mul,
    mul_sub,P.edge_relation r he,P.edge_relation s he,
    show P.odds e*(1+(P.q-1)*P.prob r A (P.ends e)) -
      P.odds e*(1+(P.q-1)*P.prob s A (P.ends e)) =
      P.odds e*(P.q-1)*(P.prob r A (P.ends e)-P.prob s A (P.ends e)) by ring,
    abs_mul,abs_of_nonneg (mul_nonneg hp P.qm_nonneg),
    abs_of_nonneg (show 0 ≤ P.q * (1+P.odds e) by positivity)]
  exact mul_le_mul_of_nonneg_right he' (abs_nonneg _)

end Quench.FK.Model
