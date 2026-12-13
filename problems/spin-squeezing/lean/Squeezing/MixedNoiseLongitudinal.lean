module

public import Squeezing.MixedCovariance

@[expose] public section

/-!
# Longitudinal second moment before a random rotation

The sum of the two transverse Pauli correlations along $X$ and $Y$
is time-independent. This supplies the remaining moment for a cloud
rotated about the charge axis.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Exchange ThermalQuench SignedReadout GuardHilbert
open Conjecture SpinTraces OAT CollectiveTraces Mixed
open scoped InnerProductSpace

variable {n : ℕ} {w : Config (n+2) → ℝ} {p : ℝ}

theorem trace_xx (n : ℕ) (x : ℝ) :
    twoTrace n x X X = (((1 + Real.cos (2*x)^n)/2 : ℝ):ℂ) := by
  have he : entry n (x:ℂ) 0 0 = 1 := by
    simp [entry,trace_environment,OAT.phase]
  have hf : twoTrace n x X X + twoYY n x = 1 := by
    norm_num [twoTrace,twoYY,Fintype.sum_bool,X,sign,he]
    ring
  rw [twoYY_exact] at hf
  push_cast
  linear_combination hf

theorem pair_xx (n : ℕ) (x : ℝ) (b : Config (n+2)) (i j : Fin (n+2)) :
    (⟪twisted b x,localOp X i (localOp X j (twisted b x))⟫_ℂ).re =
      if i=j then 1 else sgn (b i)*sgn (b j) * ((1+Real.cos (2*x)^n)/2) := by
  split_ifs with hij
  · subst j
    have he : (fun a b => ∑ k,X a k*X k b) = readoutSq 0 := by
      funext a b
      cases a <;> cases b <;> simp [X,readout_square]
    rw [same_site,he,signed_one,signed_readout_same]
    norm_num
  · have he : twoTrace n x (conjugated (b i) X) (conjugated (b j) X) =
        ((sgn (b i):ℂ)*sgn (b j))*twoTrace n x X X := by
      simp only [twoTrace,signed_X,Fintype.sum_bool]
      ring
    rw [signed_two n b x _ _ _ _ hij,he,trace_xx,←Complex.ofReal_mul,
      ←Complex.ofReal_mul,Complex.ofReal_re]

theorem x_square (n : ℕ) (x : ℝ) (b : Config (n+2)) :
    expval ((jx (n+2))^2) (twisted b x) =
      1/4 * ∑ i : Fin (n+2), ∑ j : Fin (n+2), if i=j then (1:ℝ) else
        sgn (b i)*sgn (b j) * ((1+Real.cos (2*x)^n)/2) := by
  let S := sumLocal (n+2) X
  have hs : (jx (n+2))^2 = ((1/4:ℝ):ℂ) • (S^2) := by
    rw [jx_sumLocal]
    apply ContinuousLinearMap.ext
    intro v
    change ((1/2:ℝ):ℂ) • S (((1/2:ℝ):ℂ) • S v) = ((1/4:ℝ):ℂ) • S (S v)
    rw [map_smul,smul_smul]
    norm_num
  rw [hs,expval_rsmul]
  change 1/4 * (⟪twisted b x,S (S (twisted b x))⟫_ℂ).re = _
  simp only [S,sumLocal,sum_apply,map_sum,inner_sum,Complex.re_sum,pair_xx]
  rw [Finset.sum_comm]

theorem longitudinal (h : Signs w p) (x : ℝ) :
    mean (mixture w x) ((jx (n+2))^2) =
      particles n/4*(1+((n:ℝ)+1)*p^2*((1+Real.cos (2*x)^n)/2)) := by
  have he (i j : Fin (n+2)) :
      average w (fun b => if i=j then (1:ℝ) else
        sgn (b i)*sgn (b j) * ((1+Real.cos (2*x)^n)/2)) =
        if i=j then 1 else p^2 * ((1+Real.cos (2*x)^n)/2) := by
    split_ifs with hij
    · exact average_const h.total _
    · rw [average_scale',h.second i j hij]
  rw [mixture_mean]
  simp_rw [x_square]
  rw [average_scale,average_sum]
  simp_rw [average_sum,he]
  rw [sum_site_pairs,particles]
  push_cast
  ring

end Squeezing.MixedNoise
