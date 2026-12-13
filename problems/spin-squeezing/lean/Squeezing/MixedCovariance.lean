module

public import Squeezing.MixedLocal

@[expose] public section

/-!
# Exact mixed-state covariance

For $n+2$ spins the covariance of the last two axes in units of $N/4$
has diagonal entries $1+A$ and $1$ and off-diagonal entry $B$. Here
$A$ is the excess transverse noise and $B$ measures the shear. These
identities hold for any pairwise independent signs.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators Exchange ThermalQuench SignedReadout GuardHilbert
open Conjecture SpinTraces OAT CollectiveTraces
open scoped InnerProductSpace

def polarization (n : ℕ) (p μ : ℝ) := p * Real.cos μ ^ (n+1)

def excess (n : ℕ) (p μ : ℝ) :=
  ((n:ℝ)+1)*p^2 * ((1-Real.cos (2*μ)^n)/2)

def shear (n : ℕ) (p μ : ℝ) :=
  ((n:ℝ)+1)*p*Real.sin μ * Real.cos μ^n

def determinant (n : ℕ) (p μ : ℝ) := 1 + excess n p μ - shear n p μ ^ 2

variable {n : ℕ} {w : Config (n+2) → ℝ} {p : ℝ}

theorem Signs.mean_x (h : Signs w p) (μ : ℝ) :
    mean (mixture w μ) (jx (n+2)) = particles n/2 * polarization n p μ := by
  rw [mixture_mean]
  simp_rw [signed_mean,signed_one_X,Complex.re_ofReal_mul,oneX_exact,←Complex.ofReal_cos,
    ←Complex.ofReal_pow,Complex.ofReal_re]
  rw [average_div,average_sum]
  simp only [average_scale',h.first,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,particles,polarization]
  push_cast
  ring

theorem mean_transverse (w : Config (n+2) → ℝ) (μ u v : ℝ) :
    mean (mixture w μ) (transverse (n+2) u v) = 0 := by
  simp [mixture_mean,transverse_zero,average]

theorem mean_y (w : Config (n+2) → ℝ) (μ : ℝ) :
    mean (mixture w μ) (jy (n+2)) = 0 := mean_transverse w μ 1 0

theorem mean_z (w : Config (n+2) → ℝ) (μ : ℝ) :
    mean (mixture w μ) (jz (n+2)) = 0 := by
  rw [←PathQuench.transverse_z,mean_transverse]

theorem Signs.pair (h : Signs w p) (μ u v : ℝ) (i j : Fin (n+2)) :
    average w (fun b =>
      (⟪twisted b μ,localOp (vector u v) i (localOp (vector u v) j (twisted b μ))⟫_ℂ).re) =
      if i=j then u^2+v^2 else
        p^2 * (u^2*(twoYY n μ).re) + (p+p) * (u*v*(twoYZ n μ).re) := by
  simp_rw [pair_moment]
  split_ifs with hij
  · exact average_const h.total _
  · rw [average_add,average_scale',average_scale',h.second i j hij,average_add,h.first,h.first]

theorem collective_square (μ u v : ℝ) (b : Config (n+2)) :
    expval ((transverse (n+2) u v)^2) (twisted b μ) =
      1/4 * ∑ i : Fin (n+2), ∑ j : Fin (n+2),
       (⟪twisted b μ,localOp (vector u v) i (localOp (vector u v) j (twisted b μ))⟫_ℂ).re := by
  let S := sumLocal (n+2) (vector u v)
  have hs : (transverse (n+2) u v)^2 = ((1/4:ℝ):ℂ) • (S^2) := by
    rw [transverse_vector]
    apply ContinuousLinearMap.ext
    intro x
    change ((1/2:ℝ):ℂ) • S (((1/2:ℝ):ℂ) • S x) = ((1/4:ℝ):ℂ) • S (S x)
    rw [map_smul,smul_smul]
    norm_num
  rw [hs,expval_rsmul]
  change 1/4 * (⟪twisted b μ,S (S (twisted b μ))⟫_ℂ).re = _
  simp only [S,sumLocal,sum_apply,map_sum,inner_sum,Complex.re_sum]
  rw [Finset.sum_comm]

theorem Signs.covariance (h : Signs w p) (μ u v : ℝ) :
    noise (mixture w μ) (transverse (n+2) u v) =
      particles n/4*((1+excess n p μ)*u^2 + 2*shear n p μ*u*v + v^2) := by
  rw [noise,mean_transverse,mixture_mean,zero_pow (by norm_num : 2 ≠ 0),sub_zero]
  simp_rw [collective_square]
  rw [average_scale,average_sum]
  simp_rw [average_sum,h.pair]
  have hyy : twoYY n μ = (((1 - Real.cos (2*μ)^n)/2 : ℝ) : ℂ) := by
    rw [twoYY_exact]
    push_cast
    rfl
  have hyz : twoYZ n μ = ((Real.sin μ * Real.cos μ^n : ℝ) : ℂ) := by
    rw [twoYZ_exact]
    push_cast
    rfl
  rw [sum_site_pairs,hyy,hyz,Complex.ofReal_re,Complex.ofReal_re,particles,excess,shear]
  push_cast
  ring

end Squeezing.Mixed
