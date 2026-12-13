module

public import Squeezing.SpectrumCorrection

@[expose] public section

/-!
# Exact total-spin ladder and its corrected observable
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open ChainOperators GuardHilbert Conjecture HybridGibbs
open scoped InnerProductSpace
variable {N : ℕ} {r β m : ℝ}

namespace Spin

open Radius

def bare (N : ℕ) := jx N + Complex.I • jy N
def plane (N : ℕ) (m : ℝ) := (((m*N:ℝ):ℂ)⁻¹) • bare N

theorem scalar_sub (c : ℂ) (A B : Op N) : c • (A-B) = c • A - c • B := smul_sub ..
theorem scalar_mul (c d : ℂ) (A : Op N) : c • d • A = (c*d) • A := smul_smul ..
theorem scalar_neg (c : ℂ) (A : Op N) : (-c) • A = -(c • A) := by
  apply ContinuousLinearMap.ext
  intro v
  change (-c) • A v = -(c • A v)
  exact neg_smul ..

theorem bare_star (N : ℕ) : star (bare N) = jx N - Complex.I • jy N := by
  have hx : star (jx N) = jx N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr jx_symmetric
  have hy : star (jy N) = jy N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (transverse_symmetric 1 0)
  rw [bare,star_plus,hx,star_const,hy,Complex.star_def,Complex.conj_I,scalar_neg,sub_eq_add_neg]

theorem raises (N : ℕ) (m : ℝ) :
    jz N*plane N m-plane N m*jz N = plane N m := by
  rw [plane,smul_left,smul_right,←scalar_sub]
  exact congrArg _ (Axial.spin_ladder N).raise

theorem bracket (N : ℕ) (m : ℝ) :
    plane N m * star (plane N m) - star (plane N m) * plane N m =
      (((m*N:ℝ):ℂ)⁻¹)^2 • (jz N + jz N) := by
  rw [plane,star_const,bare_star,Complex.star_def,map_inv₀,Complex.conj_ofReal,
    smul_left,smul_left,smul_right,smul_right,←scalar_sub,←scalar_sub,scalar_mul,←sq]
  exact congrArg _ (Axial.spin_ladder N).bracket

theorem norm_plane (hn : 0 < N) (hm : 0 < m) : ‖plane N m‖ ≤ m⁻¹ := by
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have hb : ‖bare N‖ ≤ (N:ℝ) := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Complex.norm_I,one_mul]
    linarith only [jx_norm N,show ‖jy N‖ ≤ (N:ℝ)/2 from transverse_norm N 1 0 (by norm_num)]
  rw [plane,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp)

theorem small (hn : 0 < N) (hm : 0 < m) :
    ‖star (plane N m)*plane N m-plane N m*star (plane N m)‖ ≤ m⁻¹^2/N := by
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have hb : ‖jz N+jz N‖ ≤ (N:ℝ) := by
    have hh : ‖jz N‖ ≤ N/2 := by
      rw [←PathQuench.transverse_z]
      exact transverse_norm N 0 1 (by norm_num)
    exact (norm_add_le _ _).trans (by linarith)
  rw [norm_sub_rev,bracket,norm_smul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp)

def raw (H : Op N) (hs : H.toLinearMap.IsSymmetric) (hc : Commute H (jz N)) (m : ℝ) :
    Magnet N where
  H := H
  Q := jz N
  A := plane N m
  hH := hs
  hQ := (Axial.spin_ladder N).symmetric
  conserved := hc
  raises := raises N m

theorem rad_nonneg (w : Magnet N) (β : ℝ) : 0 ≤ w.radial β := by
  rw [Magnet.radial,w.frame.forward]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (w.frame.prob_pos β i).le (sq_nonneg _)

end Spin

end Squeezing.RotationSpectrum
