module

public import Squeezing.MixedNoiseDensity
public import Squeezing.SpinLimit

@[expose] public section

/-!
# The mixed-state transverse uncertainty bound

Positivity of the square of $Y-BZ+ipZ$, where $B$ is the normalized
cross moment and $p$ the normalized mean spin, gives the determinant
bound directly. The only input on the axial fluctuations is their
second moment $N/4$.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Exchange Conjecture Mixed GibbsSymmetry

variable {N : ℕ} {ρ A B X : Op N}

theorem transverse_mean (ρ : Op N) (u v : ℝ) :
    mean ρ (transverse N u v) = u*mean ρ (jy N) + v*mean ρ (jz N) := by
  rw [HybridCasimir.transverse_split,mean_add,mean_scale,mean_scale]
  rfl

theorem transverse_square (ρ : Op N) (u v : ℝ) :
    mean ρ ((transverse N u v)^2) = u^2*mean ρ ((jy N)^2) +
      u*v*mean ρ (jy N*jz N+jz N*jy N) + v^2*mean ρ ((jz N)^2) := by
  rw [HybridCasimir.transverse_split]
  unfold jy
  simp only [sq,add_mul,mul_add,scalar_mul,mul_scalar,mean_add,mean_scale]
  ring

theorem transverse_normalized (ρ : Op N) (u v : ℝ) :
    4/(N:ℝ) * mean ρ ((transverse N u v)^2) =
      secondY ρ*u^2 + 2*cross ρ*u*v + secondZ ρ*v^2 := by
  rw [transverse_square,secondY,cross,secondZ]
  ring

theorem secondZ_eq (hN : 0 < N) (hq : mean ρ ((jz N)^2) = N/4) : secondZ ρ = 1 := by
  rw [secondZ,hq]
  field_simp

theorem star_shift (hA : A.toLinearMap.IsSymmetric) (hB : B.toLinearMap.IsSymmetric)
    (h : A*B-B*A = Complex.I • X) (p : ℝ) :
    star (A + ((p:ℂ)*Complex.I) • B) * (A + ((p:ℂ)*Complex.I) • B) =
      A^2 + ((p^2:ℝ):ℂ) • B^2 - (p:ℂ) • X := by
  have ha : star A = A := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hA
  have hb : star B = B := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hB
  let c := (p:ℂ)*Complex.I
  have hc : star c = -c := by
    rw [Complex.star_def,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]
  have hs (a b : ℂ) (T : Op N) : a • (b • T) = (a*b) • T := by
    apply ContinuousLinearMap.ext
    intro v
    exact smul_smul a b (T v)
  have hn : (-c) * c = ((p^2:ℝ):ℂ) := by
    rw [neg_mul,←sq,show c^2 = -(p:ℂ)^2 by rw [mul_pow,Complex.I_sq,mul_neg_one]]
    simp
  have hi : c*Complex.I = -(p:ℂ) := by
    rw [mul_assoc,←sq,Complex.I_sq,mul_neg_one]
  have ht (a : ℂ) (T : Op N) : (-a) • T = -(a • T) := by
    apply ContinuousLinearMap.ext
    intro v
    exact neg_smul a (T v)
  have he : c • (A*B) + -c • (B*A) = -((p:ℂ) • X) := by
    rw [ht,←sub_eq_add_neg,←scalar_sub,h,hs,hi,ht]
  rw [star_add A (c • B),star_smul,ha,hb,hc,add_mul,mul_add,mul_add,mul_scalar,
    scalar_mul,scalar_mul,mul_scalar,hs,hn,sq A,sq B,sub_eq_add_neg,←he]
  abel

theorem shifted_positive (hρ : 0 ≤ ρ)
    (hA : A.toLinearMap.IsSymmetric) (hB : B.toLinearMap.IsSymmetric)
    (h : A*B-B*A = Complex.I • X) (p : ℝ) :
    0 ≤ mean ρ (A^2) + p^2 * mean ρ (B^2) - p * mean ρ X := by
  have ht := mean_star_mul_nonneg hρ (A + ((p:ℂ)*Complex.I) • B)
  rw [star_shift hA hB h,mean_sub,mean_add,mean_scale,mean_scale] at ht
  exact ht

theorem uncertainty (hN : 0 < N) (hρ : 0 ≤ ρ) (hq : mean ρ ((jz N)^2) = N/4) :
    magnetization ρ ^ 2 ≤ secondY ρ - cross ρ ^ 2 := by
  have hA : (transverse N 1 (-cross ρ)).toLinearMap.IsSymmetric := transverse_symmetric _ _
  have hB : (jz N).toLinearMap.IsSymmetric := by
    rw [←PathQuench.transverse_z]
    exact transverse_symmetric _ _
  have hc := (SpinLimit.transverse_brackets N 1 (-cross ρ)).1
  rw [Complex.ofReal_one,one_mul] at hc
  have hh := shifted_positive hρ hA hB hc (magnetization ρ)
  have hu := mul_nonneg (show 0 ≤ 4/(N:ℝ) by positivity) hh
  rw [mul_sub,mul_add,transverse_normalized,secondZ_eq hN hq,
    mul_left_comm _ (magnetization ρ ^ 2),
    show 4/(N:ℝ)*mean ρ ((jz N)^2) = 1 from secondZ_eq hN hq,
    mul_left_comm _ (magnetization ρ),
    show 4/(N:ℝ)*mean ρ (jx N) = 2*magnetization ρ by rw [magnetization]; ring] at hu
  linarith only [hu]

end Squeezing.MixedNoise
