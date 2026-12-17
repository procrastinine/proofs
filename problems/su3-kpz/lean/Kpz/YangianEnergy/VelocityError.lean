import Kpz.YangianEnergy.VelocityCone
import Kpz.YangianEnergy.VelocityVariance
import Kpz.YangianEnergy.ProbeCost
import Kpz.YangianEnergy.WardRate

/-!
# Transport across a macroscopic gap

Choosing a common multiple of the two interaction ranges leaves the
speed fixed. The Gibbs state affects the constant and the exponential
rate in the remaining error.
-/

noncomputable section
open Fin.NatCast
open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Yangian.RationalSquare

open Cells Periodic

variable {N d m L n r : ℕ} [NeZero d] [NeZero m] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {x : Flows}
    (hx : width x ≤ m) (U : UniformRing (d^m) ‖(Q.localTerm hx).bond‖)

local notation "H" => Q.flow (m*L) x
local notation "S" => segmentSpin (L := m*L) (V.act v)
local notation "P" => (‖V.act v‖ * ((m*L:ℕ):ℝ))

variable {p l : ℕ} [NeZero p] {c : Flows} (hc : width c ≤ p) {K t : ℝ}

local notation "A" => S 0 (2*(m*(8*n)))
local notation "J" => Q.read v (Probe.current c) (((3*(m*(8*n)):ℕ):Fin (m*L))-1)

lemma velocity_distant (hm : p*l = m) (hn : 32*n = L) (hr : 1 ≤ r) (hrn : r ≤ n)
    (hk : 0 < K) (hK : 4*‖(Q.localTerm hc).bond‖ ≤ K)
    (ht : 0 ≤ t) (hv : speedFor K*t ≤ ((l*n:ℕ):ℝ)) :
    |Velocity.test H (Q.flow (m*L) c) A J t| ≤
      (4*U.C+2) * max U.ρ (3/4:ℝ)^r * P * ‖J‖ := by
  have hL : 4 ≤ L := by omega
  have hl : 0 < l := by
    have := NeZero.pos m
    by_contra! h
    rw [Nat.le_zero.mp h,mul_zero] at hm
    omega
  have hc₀ : 3*(m*(8*n)) = p*(24*(l*n)) := by rw [← hm]; ring
  have hw : Periodic.Around (((p*(24*(l*n)):ℕ):Fin (m*L))-1) (width c) J := by
    rw [← hc₀]
    exact Q.currentAt_around c v _
  obtain ⟨Y,hy,hnorm,herr⟩ := Q.time_local (L:=m*L) hc
    (show 1 ≤ l*n from Nat.mul_pos hl (by omega))
    (by rw [← hm,← hn]; ring) hw hc hk hK ht hv
  have hY : OnInterval m (20*n) (28*n) Y := hy.units
    (by rw [← hm]; exact le_of_eq (by ring)) (by rw [← hm]; exact le_of_eq (by ring))
  have hA : OnInterval m 0 (16*n) A := by
    rw [show 2*(m*(8*n)) = m*(16*n) by ring]
    simpa only [Nat.mul_zero] using
      (OnInterval.spin (L:=m*L) (V.act v) m 0 (16*n))
  have hz := Q.segment_mean v (hx.trans (Nat.le_mul_of_pos_right m (NeZero.pos L)))
  have h₁ := (Q.arc_pair hx U hL hA hY (r:=r) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (hz _ _))).1
  have h₂ := (norm_gibbs_le H (A * (evo (Q.flow (m*L) c) t J - Y)) 1
    (Q.flow_herm x)).trans ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left herr (norm_nonneg _)))
  rw [mul_sub,gibbs_sub] at h₂
  rw [hnorm] at h₁
  have hA' : ‖A‖ ≤ P := segmentSpin_norm ..
  have hρ : U.ρ^r ≤ max U.ρ (3/4:ℝ)^r :=
    pow_le_pow_left₀ U.rate.le (le_max_left ..) _
  have hs : (3/4:ℝ)^(l*n) ≤ max U.ρ (3/4:ℝ)^r := by
    refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
      (hrn.trans (Nat.le_mul_of_pos_left n hl))).trans ?_
    exact pow_le_pow_left₀ (by norm_num) (le_max_right ..) _
  have := U.pos
  have := U.rate
  refine (Complex.abs_re_le_norm _).trans ((norm_le_norm_sub_add _ _).trans
    ((add_le_add h₂ h₁).trans ?_))
  calc
    _ ≤ P * (2*(‖J‖ * max U.ρ (3/4:ℝ)^r)) +
        4*U.C * max U.ρ (3/4:ℝ)^r * P * ‖J‖ := by gcongr
    _ = _ := by ring

end Kpz.Yangian.RationalSquare
