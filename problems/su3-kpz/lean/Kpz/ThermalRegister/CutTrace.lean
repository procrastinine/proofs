import Kpz.ThermalTransport.Auxiliary
import Kpz.Profile.CoherentFrame
import Kpz.Yangian.Tracial

/-!
# Adding spectator matrix factors

A unital complex algebra homomorphism between full matrix algebras
preserves normalized trace. This gives exact Gibbs comparison for a
Hamiltonian and tests transported by the same map. A star homomorphism
also preserves normalized Hilbert–Schmidt norm.
-/

noncomputable section
open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalState Kpz.Profile
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.Auxiliary

variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    [Nonempty α] [Nonempty γ]

omit [Nonempty α] in
lemma ntr_hom (f : Matrix α α ℂ →ₐ[ℂ] Matrix γ γ ℂ) (X : Matrix α α ℂ) :
    ntr (f X) = ntr X := by
  have he (i j : α) :
      ntr (f (Matrix.single i i 1)) = ntr (f (Matrix.single j j 1)) := by
    have hh := ntr_mul_comm (f (Matrix.single i j 1)) (f (Matrix.single j i 1))
    rwa [← map_mul,← map_mul,single_mul_single_same,single_mul_single_same,one_mul] at hh
  have hd (i : α) : ntr (f (Matrix.single i i 1)) = (Fintype.card α:ℂ)⁻¹ := by
    have hh := congrArg (fun X => ntr (f X)) (Matrix.sum_single_one (m:=α) (α:=ℂ))
    simp only [map_sum,ntr_sum,map_one,ntr_one] at hh
    rw [sum_congr rfl (fun j _ => he j i),sum_const,card_univ,nsmul_eq_mul] at hh
    exact eq_inv_of_mul_eq_one_right hh
  rw [Matrix.matrix_eq_sum_single X,map_sum,ntr_sum,ntr_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum,ntr_sum,ntr_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    rw [show Matrix.single i i (X i i) = X i i • Matrix.single i i (1:ℂ) by
      rw [smul_single,smul_eq_mul,mul_one],map_smul,ntr_smul,ntr_smul,hd,
      ntr,trace_single_eq_same,mul_one]
  have hh := ntr_mul_comm (f (Matrix.single i i 1)) (f (Matrix.single i j (X i j)))
  rw [← map_mul,← map_mul,single_mul_single_same,one_mul,
    single_mul_single_of_ne _ _ _ _ (Ne.symm hij) _,map_zero,ntr_zero] at hh
  rw [hh,ntr,trace_single_eq_of_ne _ _ _ hij,mul_zero]

omit [Nonempty α] in
lemma normalizedHS_hom (f : Matrix α α ℂ →⋆ₐ[ℂ] Matrix γ γ ℂ) (X : Matrix α α ℂ) :
    normalizedHS (f X) = normalizedHS X := by
  have hs : f Xᴴ = (f X)ᴴ := map_star f X
  apply (sq_eq_sq₀ (normalizedHS_nonneg _) (normalizedHS_nonneg _)).mp
  rw [normalizedHS_sq,normalizedHS_sq,← hs,← map_mul]
  exact congrArg Complex.re (ntr_hom f.toAlgHom _)

omit [Nonempty α] [Nonempty γ] in
lemma weight_hom (f : Matrix α α ℂ →ₐ[ℂ] Matrix γ γ ℂ) (H : Matrix α α ℂ) (β : ℝ) :
    weight (f H) β = f (weight H β) := by
  have h := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) f f.toLinearMap.continuous_of_finiteDimensional
    (β • (-H)) ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix α α ℂ)).symm ▸ edist_lt_top _ _)
  rw [← Complex.coe_smul,map_smul,map_neg,Complex.coe_smul,Complex.coe_smul] at h
  exact h.symm

lemma gibbs_ntr (H X : Matrix α α ℂ) (β : ℝ) :
    gibbs H β X = ntr (weight H β * X) / ntr (weight H β) := by
  have he : (Fintype.card α:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [ntr,ntr,mul_div_mul_left _ _ (inv_ne_zero he)]
  rfl

lemma gibbs_hom (f : Matrix α α ℂ →ₐ[ℂ] Matrix γ γ ℂ) (H X : Matrix α α ℂ) (β : ℝ) :
    gibbs (f H) β (f X) = gibbs H β X := by
  rw [gibbs_ntr,gibbs_ntr,weight_hom,← map_mul,ntr_hom,ntr_hom]

end Kpz.ThermalTransport.Auxiliary
