module

public import Quench.Three.Characters.Model

/-!
# The positive invariant form

The tensor factors make the balancing weights transparent. The two
charged rows have twice the weight of the two neutral rows.
-/

@[expose] public section
noncomputable section

open Finset Complex
namespace Quench.Potts.Three.Modular

open FourPhase

def weight (i : Index) : ℝ := if first i then 2 else 1

def act (v : Index → ℂ) (i : Index) := ∑ j, entry i j * v j

theorem weight_pos (i : Index) : 0 < weight i := by unfold weight;split <;> norm_num

theorem detailed (i j : Index) :
    weight i * entry i j = weight j * entry j i := by
  have hc (b d : Bool) :
      ((if b then 2 else 1 : ℝ):ℂ)*colour b d =
      ((if d then 2 else 1 : ℝ):ℂ)*colour d b := by
    cases b <;> cases d <;> norm_num [colour]
  have hg (b d : Bool) : golden b d = golden d b := by cases b <;> cases d <;> rfl
  rw [entry,entry,hg (second j) (second i),weight,weight]
  linear_combination scale*golden (second i) (second j)*hc (first i) (first j)

theorem act_act (v : Index → ℂ) (i : Index) : act (act v) i = v i := by
  simp only [act,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,square]
  simp

theorem adjoint (u v : Index → ℂ) :
    ∑ i, weight i * act u i * v i = ∑ i, weight i * u i * act v i := by
  simp only [act,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination u i * v j * detailed j i

theorem act_star (v : Index → ℂ) (i : Index) : star (act v i) = act (star v) i := by
  simp only [act,star_sum,star_mul',entry_star,Pi.star_apply]

theorem invariant (v : Index → ℂ) :
    ∑ i, weight i * ‖act v i‖^2 = ∑ i, weight i * ‖v i‖^2 := by
  apply ofReal_injective
  simp only [ofReal_sum,ofReal_mul,ofReal_pow,← mul_conj',← star_def,← mul_assoc,act_star]
  rw [adjoint]
  simp only [act_act,Pi.star_apply]

theorem phase_norm (i : Index) : ‖phases.z i‖ = 1 := by
  rw [phases_eq,show (rho i : ℂ)*(2*Real.pi*I) = (↑(rho i*(2*Real.pi)):ℂ)*I by
    push_cast;ring,norm_exp_ofReal_mul_I]

theorem invariant_T (v : Index → ℂ) :
    ∑ i, weight i * ‖phases.z i * v i‖^2 = ∑ i, weight i * ‖v i‖^2 := by
  simp [phase_norm]

end Quench.Potts.Three.Modular
end
