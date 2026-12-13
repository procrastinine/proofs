module

public import Squeezing.ProductEnergyMixture

@[expose] public section

/-!
# Controlling square-root overlap by a common observable

Two states can concentrate near distinct values of a common observable
even if their density operators do not commute. Suppose a positive
observable F dominates the squared error X². The Hilbert–Schmidt norm
of X√ρ X is then bounded by the root mean square of F in ρ. Applying
this estimate on both sides controls the overlap by the inverse square
of the separation.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open Velocity GibbsSymmetry Ward GraphEnergy.Thermal
open scoped InnerProductSpace

variable {N : ℕ} {A B P Q X Y F G ρ η : Op N} {r : ℝ}

theorem cycle (A B : Op N) : mean A B = mean B A := by
  rw [mean,cyclic,←mean]

theorem positive_pair (hp : 0 ≤ P) (hq : 0 ≤ Q) (T : Op N) :
    0 ≤ mean P (star T*Q*T) := by
  obtain ⟨b,p,he,hn⟩ := positive_basis hp
  rw [cycle,Density.mean_eigen b he]
  refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (hn i)
  rw [expval,mul_apply_eq_comp,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hq).re_inner_nonneg_right _

theorem positive_cross (hp : star P = P) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 ≤ mean (P*X) (P*Y) := by
  have hh := positive_pair hy hx P
  rwa [hp,cycle,mean,mul_assoc (P*X),←mean] at hh

theorem Frame.half_positive (a : Frame ρ A) : 0 ≤ half A := by
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (show IsSelfAdjoint (half A) from a.half_star)
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  refine ⟨hs,fun v => ?_⟩
  have he : ⟪half A v,v⟫_ℂ = ⟪v,half A v⟫_ℂ := hs _ _
  change 0 ≤ (⟪half A v,v⟫_ℂ).re
  rw [he]
  change 0 ≤ expval (half A) v
  rw [diagonal_form _ a.basis (fun i => Real.exp (Real.log (a.p i)/2))
    (fun i => half_level (a.log_eigen i))]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem hs_real (A B : Op N) : mean A B ≤ hs A * hs B := by
  have hh := hs_inner (star A) B
  rw [star_star,hs_star] at hh
  exact (Complex.re_le_norm _).trans hh

theorem monotone_pair (hp : star P = P) (hx : 0 ≤ X) (hf : 0 ≤ F-X) :
    mean (P*X) (P*X) ≤ mean (P*F) (P*F) := by
  have hu := positive_cross hp hx hf
  have hv := positive_cross hp (show 0 ≤ F by
    simpa only [sub_add_cancel] using add_nonneg hf hx) hf
  rw [mul_sub,mean_sub] at hu hv
  rw [cycle (P*F) (P*X)] at hv
  linarith only [hu,hv]

theorem sandwich_square (hp : star P = P) (hx : star X = X) :
    hs (X*P*X)^2 = mean (P*X^2) (P*X^2) := by
  rw [hs_sq,star_mul,star_mul,hx,hp,mean]
  simp only [mul_assoc,sq]
  rw [cyclic X]
  simp only [mul_assoc]

theorem Frame.sandwich (a : Frame ρ A) (hx : star X = X) (hf : 0 ≤ F-X^2)
    (hs : star F = F) :
    Ward.hs (X*half A*X) ≤ rms ρ F := by
  have hp : 0 ≤ X^2 := by
    rw [sq]
    simpa only [hx] using Pointer.gram_nonneg X
  apply le_of_sq_le_sq _ Ward.prepared_nonneg
  rw [sandwich_square a.half_star hx]
  apply (monotone_pair a.half_star hp hf).trans
  apply (hs_real _ _).trans
  rw [←sq,hs_sq,ProductEnergy.rms_eq a.positive,star_mul,hs,a.half_star,
    mul_assoc F,←mul_assoc (half A),a.half_sq,mean,cyclic F,mul_assoc]

theorem Frame.sandwich_pair (a : Frame ρ A) (b : Frame η B)
    (hx : star X = X) (hf : 0 ≤ F-X^2) (hs : star F = F) :
    mean (half A) (X * half B * X) ≤ rms ρ F := by
  have he : mean (half A) (X * half B * X) = mean (X * half A * X) (half B) := by
    rw [mean,mean,←mul_assoc (half A) (X*half B) X,cyclic _ X]
    simp only [mul_assoc]
  rw [he]
  exact (hs_real _ _).trans (by rw [b.hs_half,mul_one]; exact a.sandwich hx hf hs)

theorem bridge (hp : 0 ≤ P) (hq : 0 ≤ Q) (hx : star X = X) (hy : star Y = Y)
    (he : X-Y = (r:ℂ) • (1:Op N)) :
    r^2*mean P Q ≤ 2*(mean P (X*Q*X)+mean P (Y*Q*Y)) := by
  have hu := positive_pair hp hq (X+Y)
  have hv : mean P ((X-Y)*Q*(X-Y)) = r^2*mean P Q := by
    rw [he,scalar_mul,one_mul,mul_scalar,mul_one,mean_scale,mean_scale,sq,mul_assoc]
  rw [star_add X Y,hx,hy] at hu
  rw [←hv]
  simp only [add_mul,mul_add,sub_mul,mul_sub,mean_sub,mean_add] at hu ⊢
  linarith only [hu]

theorem Frame.separation (a : Frame ρ A) (b : Frame η B)
    (hx : star X = X) (hy : star Y = Y) (he : X-Y = (r:ℂ) • (1:Op N))
    (hf : 0 ≤ F-X^2) (hg : 0 ≤ G-Y^2) (hs : star F = F) (ht : star G = G) :
    r^2*mean (half A) (half B) ≤ 2*(rms ρ F+rms η G) := by
  apply (bridge a.half_positive b.half_positive hx hy he).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine add_le_add (a.sandwich_pair b hx hf hs) ?_
  have he' : mean (half A) (Y*half B*Y) = mean (half B) (Y*half A*Y) := by
    rw [mean,mean]
    simp only [←mul_assoc]
    rw [mul_assoc _ (half B) Y,cyclic]
    simp only [mul_assoc]
  rw [he']
  exact b.sandwich_pair a hy hg ht

end Squeezing.ProductEnergy
