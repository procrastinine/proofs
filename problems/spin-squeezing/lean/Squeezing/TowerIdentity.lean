module

public import Squeezing.GuardHilbert
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-!
# Double-commutator energy identity for a filtered ordered eigenvector

The eigenvector can have any energy. The conclusion bounds a mean-energy
change. It does not by itself control the variance of the energy or show
that the filtered vector is close in norm to a single eigenvector.
-/

noncomputable section

namespace Squeezing.TowerIdentity
open Squeezing.GuardHilbert
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def comm (A B : V →L[ℂ] V) : V →L[ℂ] V := A.comp B - B.comp A

def filtered (X : V →L[ℂ] V) (g : V) (σ : ℝ) : V :=
  ((1/Real.sqrt 2:ℝ):ℂ) • (g + ((1/σ:ℝ):ℂ) • X g)

/-- The energy-weighted first moment of Xg for an arbitrary eigenvector. -/
theorem double_commutator (H X : V →L[ℂ] V) (g : V) (E : ℝ)
    (hH : H.toLinearMap.IsSymmetric) (hX : X.toLinearMap.IsSymmetric)
    (heig : H g = (E:ℂ) • g) :
    expval (comm X (comm H X)) g = 2*(expval H (X g) - E*‖X g‖^2) := by
  have hmX (u v : V) : inner ℂ (X u) v = inner ℂ u (X v) := hX u v
  have hmH (u v : V) : inner ℂ (H u) v = inner ℂ u (H v) := hH u v
  have hc : inner ℂ g (comm X (comm H X) g) =
      2*(inner ℂ (X g) (H (X g)) - (E:ℂ)*(‖X g‖:ℂ)^2) := by
    change inner ℂ g (X (H (X g) - X (H g)) - (H (X (X g)) - X (H (X g)))) = _
    rw [map_sub, inner_sub_right, inner_sub_right, inner_sub_right]
    rw [← hmX g (H (X g)), ← hmX g (X (H g)), ← hmH g (X (X g)),
      heig, map_smul, inner_smul_right, inner_smul_left, Complex.conj_ofReal,
      ← hmX g (X g), inner_self_eq_norm_sq_to_K]
    ring_nf
    rfl
  dsimp only [expval]
  rw [hc]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sub_re,
    ← Complex.ofReal_ofNat, Complex.re_ofReal_mul, Complex.ofReal_re]

private theorem sqrt_amplitude : (1 / Real.sqrt 2 : ℝ)^2 = 1/2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem inner_reversed_zero (g u : V) (h : inner ℂ g u = 0) :
    inner ℂ u g = 0 := by rw [← inner_conj_symm, h, map_zero]

private theorem filtered_inner (H X : V →L[ℂ] V) (g : V) (E σ : ℝ)
    (hH : H.toLinearMap.IsSymmetric) (hg : ‖g‖ = 1)
    (heig : H g = (E:ℂ) • g) (hzero : inner ℂ g (X g) = 0) :
    expval H (filtered X g σ) = (E + (1/σ)^2*expval H (X g))/2 := by
  have hconj := inner_reversed_zero g (X g) hzero
  have hcross : inner ℂ g (H (X g)) = 0 := by
    change inner ℂ g (H.toLinearMap (X g)) = 0
    rw [← hH]
    change inner ℂ (H g) (X g) = 0
    rw [heig, inner_smul_left, hzero, mul_zero]
  have hself : inner ℂ g g = 1 := by rw [inner_self_eq_norm_sq_to_K, hg]; norm_num
  have h1 : inner ℂ g (H g) = (E:ℂ) := by
    rw [heig, inner_smul_right, hself, mul_one]
  have h2 : inner ℂ (X g) (H g) = 0 := by
    rw [heig, inner_smul_right, hconj, mul_zero]
  have hval : inner ℂ (filtered X g σ) (H (filtered X g σ)) =
      ((1/Real.sqrt 2:ℝ):ℂ)^2 * ((E:ℂ) + ((1/σ:ℝ):ℂ)^2 * inner ℂ (X g) (H (X g))) := by
    dsimp only [filtered]
    simp only [map_smul, map_add, inner_smul_right, inner_smul_left,
      inner_add_right, inner_add_left, Complex.conj_ofReal, h1, h2, hcross]
    ring
  dsimp only [expval]
  rw [hval]
  simp only [← Complex.ofReal_pow, sqrt_amplitude, Complex.re_ofReal_mul,
    Complex.add_re, Complex.ofReal_re]
  ring

/-- Exact energy shift of (g+Xg/σ)/√2. -/
theorem energy_identity (H X : V →L[ℂ] V) (g : V) (E σ : ℝ)
    (hH : H.toLinearMap.IsSymmetric) (hX : X.toLinearMap.IsSymmetric)
    (hg : ‖g‖ = 1) (heig : H g = (E:ℂ) • g) (hzero : inner ℂ g (X g) = 0)
    (hσ : σ = ‖X g‖) (hσpos : 0 < σ) :
    expval H (filtered X g σ) - E = expval (comm X (comm H X)) g / (4*σ^2) := by
  rw [filtered_inner H X g E σ hH hg heig hzero, double_commutator H X g E hH hX heig, ← hσ]
  field_simp
  ring

/-- Uniform O(1/N) change in the mean energy of an ordered eigenstate.
    N can be a positive real bound, in particular the natural particle count. -/
theorem ordered_energy_bound (H X : V →L[ℂ] V) (g : V) (E σ N c K : ℝ)
    (hH : H.toLinearMap.IsSymmetric) (hX : X.toLinearMap.IsSymmetric)
    (hg : ‖g‖ = 1) (heig : H g = (E:ℂ) • g) (hzero : inner ℂ g (X g) = 0)
    (hσ : σ = ‖X g‖) (hN : 0 < N) (hc : 0 < c)
    (hordered : c*N^2 ≤ σ^2) (hlocal : ‖comm X (comm H X)‖ ≤ K*N) :
    |expval H (filtered X g σ) - E| ≤ K/(4*c*N) := by
  have hσnonneg : 0 ≤ σ := hσ ▸ norm_nonneg _
  have hσpos : 0 < σ := by
    by_contra! h
    have hz := le_antisymm h hσnonneg
    rw [hz] at hordered
    nlinarith [mul_pos hc (sq_pos_of_pos hN)]
  rw [energy_identity H X g E σ hH hX hg heig hzero hσ hσpos,
    abs_div, abs_of_pos (by positivity : 0 < 4*σ^2)]
  have hOp := (abs_expval_le (comm X (comm H X)) g hg).trans hlocal
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hlocal) hN
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have h1 := mul_le_mul_of_nonneg_right hOp (by positivity : 0 ≤ 4*c*N)
  nlinarith [mul_le_mul_of_nonneg_left hordered hK]

end Squeezing.TowerIdentity
