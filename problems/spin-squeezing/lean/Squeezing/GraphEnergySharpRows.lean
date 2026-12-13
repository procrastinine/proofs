module

public import Squeezing.GraphEnergySharpXXZ
public import Squeezing.DiffuseParity
public import Squeezing.ProductEnergyOverlap
public import Squeezing.ProductEnergyTrajectory

@[expose] public section

/-!
# Centered row fields in a product state

The mean square of a weighted field is determined by the diagonal
spin length and the two-site means. On the polarization axis the
coherent part cancels exactly after centering.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Ward (prepared_sq)
open ProductEnergy (rms spinLog)

variable {N : ℕ} {A : Single} {P : Mat N} {t u m p : ℝ} {σ : Op N}

theorem row_square (h : Regular P 0) (i : Fin N) (d : Density σ) (ha : Axis A)
    (he : ∀ j k : Fin N, j ≠ k → mean σ (localOp A j * localOp A k) = t) :
    mean σ (row A (P i) * row A (P i)) = (t+(1-t)*rowSq P i)/4 := by
  have hh (j k) :
      mean σ (((P i j:ℂ)*(P i k:ℂ)) • (site A j * site A k)) =
        (P i j*P i k)*t/4 + if j=k then (1-t)*(P i j)^2/4 else 0 := by
    rw [←Complex.ofReal_mul,mean_scale,site,site,GibbsSymmetry.scalar_mul,
      GibbsSymmetry.mul_scalar,show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,
      mean_scale,mean_scale]
    by_cases h₁ : j=k
    · subst k
      rw [ha.square,mean_one d.trace,ite_eq_left rfl]
      ring
    rw [he j k h₁,ite_eq_right h₁]
    ring
  rw [row_product,mean_sum]
  simp only [mean_sum,hh,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    ←Finset.sum_div,←Finset.sum_mul,←Finset.mul_sum,h.rows,mul_one,rowSq]
  ring

theorem row_x_mean (h : Regular P 0) (i : Fin N) (m : ℝ) :
    mean (state N (2*m) 0) (row X (P i)) = m := by
  rw [row,mean_sum]
  simp only [mean_scale,DiffuseSpin.x_site,←Finset.sum_mul,h.rows]
  ring

theorem row_x_rms (h : Regular P 0) (i : Fin N) (d : Density (state N (2*m) 0)) :
    rms (state N (2*m) 0) (row X (P i) - (m:ℂ) • (1:Op N))^2 ≤ rowSq P i / 4 := by
  let S := row X (P i)
  have hs : star (S - (m:ℂ) • (1:Op N)) = S - (m:ℂ) • (1:Op N) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      ((row_symmetric x_axis _).sub (scalar_symmetric (self_one _) m))
  rw [rms,prepared_sq d.positive,hs]
  change mean _ ((S - (m:ℂ) • 1)*(S - (m:ℂ) • 1)) ≤ _
  rw [sub_mul,mul_sub,mul_sub,GibbsSymmetry.mul_scalar,mul_one,GibbsSymmetry.scalar_mul,
    one_mul,GibbsSymmetry.scalar_mul,one_mul,mean_sub,mean_sub,mean_sub,
    mean_scale,mean_scale,mean_scale,mean_one d.trace]
  unfold S
  rw [row_x_mean h,row_square h i d x_axis (fun _ _ => product_xx _)]
  linarith only [mul_nonneg (sq_nonneg m) (rowSq_nonneg P i)]

theorem row_perp_rms (h : Regular P 0) (i : Fin N) (d : Density (state N p 0))
    (ha : A = Y ∨ A = Z) :
    rms (state N p 0) (row A (P i))^2 ≤ rowSq P i / 4 := by
  have hx : Axis A := Or.inr ha
  rw [rms,prepared_sq d.positive,hx.row_star,
    row_square h i d hx (fun _ _ hj => product_perp _ hj ha)]
  simp

theorem product_log_frame (N : ℕ) (hm : Phase u m) :
    Nonempty (ProductEnergy.Frame (state N (2*m) 0) (spinLog N (u*m))) := by
  have hh : Nonempty (ProductEnergy.Frame (state N (Real.tanh (u*m)) 0) (spinLog N (u*m))) :=
    ⟨product_frame N (u*m)⟩
  rwa [hm.fixed] at hh

end Squeezing.GraphEnergy.Sharp
