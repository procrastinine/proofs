module

public import Quench.Three.Characters.SeriesCusp
public import Quench.Three.Characters.Weights
public import Quench.Three.Characters.ThetaCusp

/-!
# The four theta quotients as a candidate for the limiting partition function

Balancing the inversion matrix gives equality of the two single-variable
inversion actions. Each slice has the vacuum character of the other
variable as coefficient of its leading term.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Complex FourPhase
open scoped Real

variable {z t : ℂ}

def candidate (z t : ℂ) := ∑ i, weight i * f i z * f i t

theorem candidate_symm (z t : ℂ) : candidate z t = candidate t z := by
  exact sum_congr rfl fun i _ => by ring

theorem candidate_diff (hz : 0 < z.im) (ht : 0 < t.im) :
    DifferentiableAt ℂ (fun u => candidate u t) z ∧ DifferentiableAt ℂ (candidate z) t := by
  constructor
  · exact DifferentiableAt.fun_sum fun i _ => ((f_diff i z hz).const_mul _).mul_const _
  exact DifferentiableAt.fun_sum fun i _ => (f_diff i t ht).const_mul _

theorem candidate_swap_S (hz : 0 < z.im) (ht : 0 < t.im) :
    candidate (-(1/z)) t = candidate z (-(1/t)) := by
  simpa only [candidate,f_S _ z hz,f_S _ t ht,act] using
    adjoint (fun i => f i z) (fun i => f i t)

theorem character_lead (i : Index) : Lead (f i) (if i = 0 then 1 else 0) := by
  rcases eq_or_ne i 0 with rfl|hi
  · rw [ite_eq_left rfl]
    unfold Lead principal
    simp only [one_mul]
    exact f_lead 0
  rw [ite_eq_right hi]
  have hp : 0 < rho i := by fin_cases i <;> norm_num [rho,number] at *
  apply Lead.of_decay
  simpa only [turn,sub_add_cancel,add_zero] using (f_lead i).add (turn_zero hp)

theorem character_nonzero : ∃ z : ℂ, 0 < z.im ∧ f 0 z ≠ 0 := by
  by_contra! h
  have hz : Lead (f 0) 0 := by
    apply Lead.of_decay
    exact tendsto_nhds_of_eventually_eq
      (((tendsto_comap : Tendsto im (comap im atTop) atTop).eventually
        (eventually_gt_atTop 0)).mono h)
  have hh := hz.unique (character_lead 0)
  simp at hh

theorem lead_sum {G : Index → ℂ → ℂ} {c : Index → ℂ} (h : ∀ i, Lead (G i) (c i)) :
    Lead (fun z => ∑ i, G i z) (∑ i, c i) := by
  have ht := tendsto_finsetSum (f := fun i z => G i z - c i * principal z)
    (a := fun _ => (0:ℂ)) univ (fun i _ => h i)
  simpa only [Lead,sum_sub_distrib,← sum_mul,sum_const_zero] using ht

theorem candidate_lead (t : ℂ) : Lead (fun z => candidate z t) (f 0 t) := by
  have hh := lead_sum (G := fun i z => weight i * f i z * f i t)
    (c := fun i => (weight i * f i t) * (if i = 0 then (1:ℂ) else 0))
    (fun i => ((character_lead i).mul _).congr (.of_forall fun _ => by ring))
  simpa only [candidate,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true,
    show weight 0 = 1 from rfl,ofReal_one,one_mul] using hh

end Quench.Potts.Three.Modular
end
