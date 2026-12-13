module

public import Quench.Rapidities.Analytic
public import Quench.Rapidities.Solution
public import Quench.Bethe.Cosine
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Positivity of the actual Jacobian of the root equations
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

variable {p : ℝ × ℝ}

def jacobian (p : ℝ × ℝ) (u : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  fderiv ℝ (equations n) (p,u) ∘L .inr ℝ (ℝ × ℝ) (Fin n → ℝ)

theorem jacobian_deriv (hp : p ∈ region) (u v : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun t : ℝ => equations n (p,u + t • v) j) (jacobian p u v j) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u
  have h₂ := (hasDerivAt_const (0:ℝ) p).prodMk h₁
  have h₃ := (equations_analytic hp.1 u).differentiableAt.hasFDerivAt
  exact hasDerivAt_pi.mp (h₃.comp_hasDerivAt_of_eq _ h₂ (by simp)) j

theorem jacobian_apply (hp : p ∈ region) (u v : Fin n → ℝ) (j : Fin n) :
    jacobian p u v j = deriv (ray p.1 u) (u j) * v j +
      ∑ k, phaseDensity p.1 1 (u j - u k) * v k := by
  let y (j : Fin n) (t : ℝ) := (u + t • v) j
  have hy (k : Fin n) : HasDerivAt (y k) (v k) 0 := by
    simpa only [y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (v k)).const_add (u k)
  have hg := region_gamma hp
  have hf := (phaseAngle_deriv hg.1 (show (0:ℝ) < 1/2 by norm_num)
    (by linarith [hg.2,pi_pos]) (y j 0)).comp 0 (hy j)
  have ht := phaseAngle_deriv hg.1 one_pos (by linarith [hg.2])
  have h₁ (k : Fin n) : HasDerivAt (fun t => phaseAngle p.1 1 (y j t - y k t))
      (phaseDensity p.1 1 (y j 0 - y k 0) * (v j - v k)) 0 :=
    (ht _).comp 0 ((hy j).sub (hy k))
  have h₂ := (((hf.const_mul (2*(n:ℝ))).sub
    (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => h₁ k))).sub_const (quantum j)).sub_const p.2
  have he := (jacobian_deriv hp u v j).unique h₂
  rw [he,(ray_deriv hg u _).deriv]
  simp only [y,zero_smul,add_zero,mul_sub,sum_sub_distrib,← Finset.sum_mul]
  ring

theorem Good.definite (h : Good p u) (hp : p ∈ region) (d : DressAt p.1)
    {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < ∑ j, v j * (jacobian p u v j) := by
  have hs (j : Fin n) : 0 < deriv (ray p.1 u) (u j) := h.crossing hp d (h.root j)
  have ht : 0 < ∑ j, v j * (deriv (ray p.1 u) (u j) * v j) := by
    have he (j : Fin n) : v j * (deriv (ray p.1 u) (u j) * v j) =
        deriv (ray p.1 u) (u j) * v j ^ 2 := by ring
    simp_rw [he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact sum_pos' (fun j _ => mul_nonneg (hs j).le (sq_nonneg _))
      ⟨i,mem_univ _,mul_pos (hs i) (sq_pos_of_ne_zero hi)⟩
  simp only [jacobian_apply hp,mul_add,sum_add_distrib]
  exact add_pos_of_pos_of_nonneg ht (d.scattering.squares d.positive u v)

theorem Good.invertible (h : Good p u) (hp : p ∈ region) (d : DressAt p.1) :
    (jacobian p u).IsInvertible := by
  have hk : (jacobian p u).toLinearMap.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun v hv => ?_
    change jacobian p u v = 0 at hv
    by_contra h₀
    have he := h.definite hp d h₀
    simp [hv] at he
  have hr : (jacobian p u).toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp hk))
  exact ⟨ContinuousLinearEquiv.ofBijective (jacobian p u) hk hr,rfl⟩

end Quench.Bethe
end
