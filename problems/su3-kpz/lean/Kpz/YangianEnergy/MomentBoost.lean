import Kpz.YangianEnergy.MomentSupport

/-!
# Invariance of the physical boundary observable under the boost

The derivative in the successor direction is a connected
expectation. The finite-ring boost equation rewrites it as a
canonical correlation at the seam and two distant endpoint
correlations. Each term vanishes in the thermodynamic limit.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


open Cells Filter Topology
namespace RationalSquare

variable {N d m n : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ)

/-- The derivative of the first spatial moment vanishes under the
boost at every point with finite support in the hierarchy. -/
theorem moment_boost (x : Flows) : direction (Q.moment v) x (shift x) = 0 := by
  let m := 2 * width x + 3
  let _ : NeZero m := ⟨by unfold m; omega⟩
  have hm : 2 < m := by unfold m; omega
  have hx : 2 * width x < m := by unfold m; omega
  have h₁ : width x ≤ m := by omega
  have h₂ : width x+1 ≤ m := by omega
  have h₃ := (width_shift x).trans h₂
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := Q.canonical_crossing v hx
  obtain ⟨D,hd,hf⟩ := Q.flux_norm h₂
  obtain ⟨U⟩ := UniformRing.exists_uniform (d^m) (norm_nonneg (Q.localTerm h₁).bond)
  let K := C * D * 32^3 * (‖V.act v‖ * m * 32)^2
  let M := 32 * U.C * ‖Q.h8‖ * ‖V.act v‖^2 * ((m:ℝ)*32)^4
  have ht : Tendsto (fun n : ℕ => K*((n:ℝ)^5*ρ^n) + M*((n:ℝ)^4*U.ρ^n)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one 5 hp.le hr).const_mul K).add
      ((tendsto_pow_const_mul_const_pow_of_lt_one 4 U.rate.le U.decay).const_mul M)
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto (Q.moment_derivative_limit v h₁ h₃).abs ht ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let _ : NeZero n := ⟨by omega⟩
  have hl : 4 ≤ n*32 := by omega
  have hs := Nat.le_mul_of_pos_right m (NeZero.pos (n*32))
  have hL := hl.trans (Nat.le_mul_of_pos_left (n*32) (NeZero.pos m))
  have hj : 1 ≤ m*(n*16) := Nat.mul_pos (NeZero.pos m) (by omega)
  let p : Fin (m*(n*32)) := ⟨m*(n*16)-1, by
    have := Nat.mul_le_mul_left m (show n*16 ≤ n*32 by omega)
    omega⟩
  have hp' : p.val+1 = m*(n*16) := by unfold p; dsimp; omega
  let A := crossing (L := m*(n*32)) (V.act v) (m*(n*12)) (m*(n*16)) (m*(n*20))
  have hsaw := Q.saw_pair v hL (h₂.trans hs) p 0 A
  have hdv := (Q.momentCurve_hasDerivAt v h₁ h₃ (n := n) 0).deriv
  simp only [tilt, one_smul, zero_smul, add_zero] at hsaw hdv
  rw [hdv, abs_neg, eq_sub_of_add_eq hsaw]
  refine (Complex.abs_re_le_norm _).trans ((norm_sub_le ..).trans (add_le_add ?_ ?_))
  · have hu := he hl hn (show n ≤ n*12 by omega)
      (show n*12 ≤ n*16 by omega) (show n*16 ≤ n*20 by omega) (by omega)
    have hw := hf hl
    rw [norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans ?_
    calc
      _ = C * ρ^n * (((m*(n*32):ℕ):ℝ) * ‖Q.seamFlux (L := m*(n*32)) x‖) *
          (‖V.act v‖ * (m*(n*32):ℕ))^2 := by ring
      _ ≤ C * ρ^n * (D * ((n*32:ℕ):ℝ)^3) * (‖V.act v‖ * (m*(n*32):ℕ))^2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) (sq_nonneg _)
      _ = _ := by unfold K; push_cast; ring
  · refine (Q.saw_crossing v h₁ hl U hm hn (show n+1 ≤ n*12 by omega)
      (show n*12+2*n+2 ≤ n*16 by omega) (show n*16+2*n+2 ≤ n*20 by omega)
      (by omega) p hp').trans_eq ?_
    unfold M
    push_cast
    ring

end RationalSquare
end Kpz.Yangian
