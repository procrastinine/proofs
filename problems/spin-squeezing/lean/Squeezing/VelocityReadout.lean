module

public import Squeezing.VelocityTangent

@[expose] public section

/-!
# The measured transverse spin is a corrected charged increment

It suffices that the initial ensemble has the thermal means of invariant
observables and that A minus its adjoint has ordinary fluctuation size.
To bound A²−1 on the right of the increment, separate A(A−A*) from AA*−1.
The latter is the reversed radial error and has a definite charge after
left multiplication by the adjoint increment.
-/

noncomputable section
namespace Squeezing.Velocity
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum RotationSpectrum.Radius Filter
open scoped Topology

section Finite

variable {N k : ℕ} {H A Q σ : Op N} {β C R t M : ℝ}

def observed (H A : Op N) (R t : ℝ) :=
  (2:ℂ)⁻¹ • ((-Complex.I*((R/t:ℝ):ℂ)) • (translate H A t-star (translate H A t)))

theorem observed_identity (H A : Op N) (R t : ℝ) :
    let G := jump H A R t
    jump H (correct A) R t-observed H A R t =
      tangentError H A R t + (2:ℂ)⁻¹ •
        (star G*A*(A-star A) + star G*(A*star A-1) -
          (-Complex.I*((R/t:ℝ):ℂ)) • (A-star A)) := by
  dsimp only [observed,tangentError]
  simp only [jump_formula,Radius.star_const,Radius.star_minus,Complex.star_def,map_mul,
    map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg,sq,
    mul_sub,sub_mul,mul_one,smul_left,mul_assoc]
  module

theorem reversed_radial_op (H A : Op N) (R t : ℝ) :
    star (jump H A R t)*(A*star A-1) =
      jump H (star A) R t*(1-star (star A)*star A) := by
  rw [jump_star,star_star]
  apply ContinuousLinearMap.ext
  intro v
  simp only [mul_apply_eq_comp,sub_apply,neg_apply,map_sub]
  abel

theorem reversed_radial (h : H.toLinearMap.IsSymmetric) (hc : Commute H Q)
    (hq : Q.toLinearMap.IsSymmetric) (ha : Charged Q A 1)
    (hf : ∀ T, Commute Q T → mean σ T = gibbs H T β) :
    Ward.prepared σ (star (jump H A R t)*(A*star A-1)) =
      thermal H (jump H (star A) R t*(1-star (star A)*star A)) β := by
  have hr : Charged Q (A*star A-1) 0 := by
    have hh := ha.mul (ha.adjoint hq)
    rw [add_neg_cancel] at hh
    exact hh.sub (Charged.identity Q)
  rw [(((jump_charge (R:=R) (t:=t) h hc ha).adjoint hq).mul hr).fixed hq hf,
    reversed_radial_op]

theorem observed_residual (h : H.toLinearMap.IsSymmetric) (hσ : 0 ≤ σ)
    (a : Average A k C (R^2)) (hr : 0 < R) (ht : 0 < t)
    (hal : Ward.prepared σ (A-star A) ≤ M/R) :
    Ward.prepared σ (jump H (correct A) R t-observed H A R t) ≤
      Ward.prepared σ (tangentError H A R t) +
        2⁻¹ * (Ward.prepared σ (jump H (star A) R t*(1-star (star A)*star A)) +
          (2*C*C+1)*M/t) := by
  have hv : R/t * Ward.prepared σ (A-star A) ≤ M/t := by
    refine (mul_le_mul_of_nonneg_left hal (by positivity : 0 ≤ R/t)).trans_eq ?_
    field_simp
  have hb := Expansion.norm a
  have hp := a.positive
  have hu : Ward.prepared σ (star (jump H A R t)*A*(A-star A)) ≤ 2*C*C*(M/t) := by
    refine (prepared_mul hσ).trans ?_
    rw [mul_assoc (2:ℝ) C C]
    have hu : ‖star (jump H A R t)*A‖ ≤ R/t * (2*(C*C)) := by
      refine (norm_mul_le _ _).trans ?_
      rw [Magnet.star_norm]
      exact (mul_le_mul ((jump_norm h hr ht).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hb (by norm_num)) (by positivity)))
        hb (norm_nonneg _) (by positivity)).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_right hu Ward.prepared_nonneg).trans ?_
    rw [mul_comm (R/t),mul_assoc]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  rw [observed_identity]
  refine (prepared_add hσ).trans ?_
  rw [prepared_smul hσ,norm_inv,
    show ‖(2:ℂ)‖=2 by norm_num]
  refine add_le_add_right (mul_le_mul_of_nonneg_left
    ((prepared_sub hσ).trans ((add_le_add_left (prepared_add hσ) _).trans ?_))
    (by positivity)) _
  rw [reversed_radial_op,prepared_smul hσ,norm_mul,norm_neg,
    Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hr ht)]
  exact (add_le_add (add_le_add_left hu _) hv).trans_eq (by ring)

theorem observed_bound (h : H.toLinearMap.IsSymmetric) (hc : Commute H Q)
    (hq : Q.toLinearMap.IsSymmetric) (ha : Charged Q A 1)
    (hσ : 0 ≤ σ) (hf : ∀ T, Commute Q T → mean σ T = gibbs H T β)
    (a : Average A k C (R^2)) (hr : 0 < R) (ht : 0 < t)
    (hal : Ward.prepared σ (A-star A) ≤ M/R) :
    Ward.prepared σ (jump H (correct A) R t-observed H A R t) ≤
      thermal H (tangentError H A R t) β +
        2⁻¹ * (thermal H (jump H (star A) R t*(1-star (star A)*star A)) β +
          (2*C*C+1)*M/t) := by
  refine (observed_residual h hσ a hr ht hal).trans_eq ?_
  rw [(tangent_charge h hc hq ha).fixed hq hf,←reversed_radial_op,reversed_radial h hc hq ha hf,reversed_radial_op]

end Finite

variable {α : Type*} {l : Filter α} {N : α → ℕ}
  {H A Q σ : ∀ i, Op (N i)} {R t : α → ℝ} {k : ℕ} {β K C M : ℝ}

theorem OrderedPath.readout (p : OrderedPath l H A R t k K C β)
    (hq : ∀ i, (Q i).toLinearMap.IsSymmetric) (hc : ∀ i, Commute (H i) (Q i))
    (ha : ∀ i, Charged (Q i) (A i) 1) (hσ : ∀ i, 0 ≤ σ i)
    (hf : ∀ i T, Commute (Q i) T → mean (σ i) T = gibbs (H i) T β)
    (hal : ∀ᶠ i in l, Ward.prepared (σ i) (A i-star (A i)) ≤ M/R i) :
    Tendsto (fun i => Ward.prepared (σ i)
      (jump (H i) (correct (A i)) (R i) (t i)-observed (H i) (A i) (R i) (t i)))
      l (𝓝 0) := by
  have ht := (tendsto_inv_atTop_zero.comp p.waiting).const_mul ((2*C*C+1)*M)
  have hb := p.tangent.add ((p.reversed.radial_left.add ht).const_mul 2⁻¹)
  rw [mul_zero,add_zero,mul_zero,add_zero] at hb
  refine squeeze_zero' (Eventually.of_forall fun _ => Ward.prepared_nonneg) ?_ hb
  filter_upwards [p.average,p.time,hal] with i ai ti hi
  simpa only [Function.comp_apply,div_eq_mul_inv] using!
    observed_bound (p.hermitian i) (hc i) (hq i) (ha i) (hσ i) (hf i) ai (p.scale i) ti hi

end Squeezing.Velocity
