module

public import Squeezing.StarSectors

@[expose] public section

/-!
# The physical covariance on both spin sectors
-/

noncomputable section
namespace Squeezing.Star
open Filter
open scoped Topology

open ChainOperators Exchange SpinBath Mixed MixedNoise PairNoise
open scoped InnerProductSpace

variable {N : ℕ}

/-- Main spin representation before predicting the measured spin from Z. -/
def symmetric (N : ℕ) (s H F : ℝ) : Components N :=
  ((s:ℂ)-Complex.I) • main N 0 + (H:ℂ) • main N 1 + (F:ℂ) • main N 2

def excited (N : ℕ) (L M : ℂ) : Components N :=
  L • dark N 0 + M • dark N 1

def shift (N : ℕ) (H F : ℝ) := normalized N 2*H+normalized N 3*F

def polynomialNoise (N : ℕ) (H F : ℝ) :=
  (normalized N 3-normalized N 2^2)*H^2 +
  2*(normalized N 4-normalized N 2*normalized N 3)*H*F +
  (normalized N 5-normalized N 3^2)*F^2

def transitionNoise (N : ℕ) (L M : ℂ) :=
  (L.re+M.re)^2+(L.im+M.im)^2 + (normalized N 2-1)*(M.re^2+M.im^2)

def predicted (N : ℕ) (H F : ℝ) (L M : ℂ) :=
  1 + polynomialNoise N H F + transitionNoise N L M

theorem projection (hN : 0 < N) (s H F : ℝ) :
    fit (main N 0) (symmetric N s H F) = s + shift N H F := by
  simp only [fit,symmetric,inner_add_right,inner_smul_right,main_inner]
  norm_num [first hN,shift]
  ring

theorem main_noise (hN : 0 < N) (s H F : ℝ) :
    noise (main N 0) (symmetric N s H F) = 1+polynomialNoise N H F := by
  rw [PairNoise.noise,projection hN,@norm_sq_eq_re_inner ℂ _ _ _ _ (symmetric N s H F)]
  simp only [symmetric,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,main_inner]
  norm_num [RCLike.re_to_complex,first hN,shift,polynomialNoise]
  ring

theorem excited_norm (hN : 0 < N) (L M : ℂ) :
    ‖excited N L M‖^2 = transitionNoise N L M := by
  rw [@norm_sq_eq_re_inner ℂ _ _ _ _ (excited N L M)]
  simp only [excited,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,dark_inner]
  norm_num [RCLike.re_to_complex,first hN,zeroth,transitionNoise]
  ring

theorem perpendicular (N : ℕ) (s H F : ℝ) (L M : ℂ) :
    fit (main N 0) (excited N L M)=0 ∧ fit (symmetric N s H F) (excited N L M)=0 := by
  simp only [fit,symmetric,excited,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    orthogonal]
  simp

theorem predicted_ge (hN : 0 < N) (H F : ℝ) (L M : ℂ) :
    1 ≤ predicted N H F L M := by
  have hu := noise_nonneg (unit hN) ((H:ℂ) • main N 1 + (F:ℂ) • main N 2)
  have hh : 0 ≤ polynomialNoise N H F := by
    rw [PairNoise.noise,@norm_sq_eq_re_inner ℂ _ _ _ _ ((H:ℂ) • main N 1 + (F:ℂ) • main N 2)] at hu
    simp only [fit,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,main_inner] at hu
    norm_num [RCLike.re_to_complex] at hu
    unfold polynomialNoise
    linarith only [hu]
  rw [predicted,←excited_norm hN]
  linarith only [hh,sq_nonneg ‖excited N L M‖]

end Squeezing.Star
