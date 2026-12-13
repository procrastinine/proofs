module

public import Squeezing.GraphSpinSparseThreshold
public import Squeezing.GraphEnergyTorusSequence

@[expose] public section

/-!
# The angular error along sequences of periodic power-law magnets
-/

noncomputable section
namespace Squeezing.GraphSpin.Sparse
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange TowerIdentity
open scoped InnerProductSpace

variable {N l k R : ℕ} {B : Mat N} {b : ℝ} {I J : Finset (Fin N)}

open Filter OAT CubicTime
open GraphCost (particles_top)
open GraphEnergy.Torus (Point side_two strengths)
open scoped Topology

variable {d : ℕ} {n L : ℕ → ℕ} [∀ k, NeZero (L k)] {p J Jz r q : ℝ}

def angular (e : ∀ k, Fin (n k+2) ≃ Point d (L k)) (p J Jz : ℝ) (k : ℕ) :=
  error (residual (Torus.profile (e k) p) Jz - residual (Torus.profile (e k) p) J)
    (strengths e p J Jz k)

theorem angular_pos (e : ∀ k, Fin (n k+2) ≃ Point d (L k)) (p J Jz : ℝ) (k : ℕ) :
    0 < angular e p J Jz k :=
  error_pos _ (by omega) (xxzCost_pos _ _ _)

theorem angular_generic (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
    (hd : 0 < d) (hp : 0 ≤ p) (hp' : p < d) (J Jz : ℝ) (k : ℕ) :
    angular e p J Jz k ≤ (2*|Jz-J|+1) * strengths e p J Jz k :=
  regular_error (Torus.regular (e k) hd (side_two (e k)) hp hp') (by omega)
    (Torus.gap_pos hd hp').le (xxzCost_pos _ _ _).le _ _

theorem angular_power (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
    (hd : 0 < d) (hp : 0 ≤ p) (hp' : p < d) (hs : (d:ℝ) < 2*p)
    (hz : 0 ≤ Jz) (hj : Jz ≤ J) (k : ℕ) :
    angular e p J Jz k ≤ angularConstant d p J Jz * particles (n k)^angularExponent d p := by
  simpa only [angular,strengths,Nat.cast_add,Nat.cast_ofNat,particles] using
    torus_error (e k) hd (side_two (e k)) hp hp' hs hz hj

theorem angular_limit (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
    (hn : Tendsto n atTop atTop) (hd : 0 < d) (hp : 0 ≤ p) (hp' : p < d)
    (hz : 0 ≤ Jz) (hj : Jz ≤ J) (hq : 0 < q) (h : angularExponent d p < q) :
    Tendsto (fun k => angular e p J Jz k / particles (n k)^q) atTop (𝓝 0) := by
  have hn' (k) : 0 ≤ angular e p J Jz k / particles (n k)^q :=
    div_nonneg (angular_pos _ _ _ _ _).le (Real.rpow_nonneg (size_pos _).le _)
  rcases le_or_gt (2*p) d with hs|hs
  · have hh := (Torus.strength_limit e hn hd hp hp' hz hj hq
      (hs.trans_lt (Torus.strict_power hd hq))).const_mul (2*|Jz-J|+1)
    rw [mul_zero] at hh
    refine squeeze_zero hn' (fun k => ?_) hh
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (angular_generic e hd hp hp' J Jz k)
      (Real.rpow_nonneg (size_pos _).le _)
  have hh := (tendsto_const_nhds (x:=angularConstant d p J Jz)).div_atTop
    ((tendsto_rpow_atTop (sub_pos.mpr h)).comp (particles_top hn))
  refine squeeze_zero hn' (fun k => ?_) hh
  refine (div_le_div_of_nonneg_right (angular_power e hd hp hp' hs hz hj k)
    (Real.rpow_nonneg (size_pos _).le q)).trans_eq ?_
  change _ = angularConstant d p J Jz / particles (n k) ^ (q-angularExponent d p)
  rw [Real.rpow_sub (size_pos _),div_div_eq_mul_div]

theorem angular_scale (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
    (hd : 0 < d) (hp : 0 ≤ p) (hp' : p < d) (hz : 0 ≤ Jz) (hj : Jz ≤ J)
    (hq : 0 < q) (h : angularExponent d p ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, angular e p J Jz k ≤ C * particles (n k)^q := by
  rcases le_or_gt (2*p) d with hs|hs
  · have hc := Torus.coefficient_pos hd (hz.trans hj) hq p
    refine ⟨(2*|Jz-J|+1)*Torus.coefficient d p J q,by positivity,fun k => ?_⟩
    rw [mul_assoc]
    exact (angular_generic e hd hp hp' J Jz k).trans
      (mul_le_mul_of_nonneg_left (Torus.strength_power e hd hp hp' hz hj hq
        (hs.trans (Torus.strict_power hd hq).le) k) (by positivity))
  have hc := angularConstant_pos hd hp' hs (hz.trans hj) Jz
  refine ⟨_,hc,fun k => (angular_power e hd hp hp' hs hz hj k).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by unfold particles; linarith only [Nat.cast_nonneg (α:=ℝ) (n k)]) h) hc.le

theorem angular_small (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
    (hn : Tendsto n atTop atTop) (hd : 0 < d) (hp : 0 ≤ p) (h : p < nuSmall*d)
    (hz : 0 ≤ Jz) (hj : Jz ≤ J) :
    GraphCost.Small n (angular e p J Jz) := by
  rw [←threshold_small] at h
  have ht := threshold_range hd le_rfl h.le
  simp only [GraphCost.Small,Real.sqrt_eq_rpow]
  exact angular_limit e hn hd hp ht hz hj (by norm_num) ((exponent_lt_iff hd ht le_rfl).mpr h)

theorem angular_sharp (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
    (hn : Tendsto n atTop atTop) (hd : 0 < d) (hp : 0 ≤ p) (h : p < nuSharp*d)
    (hz : 0 ≤ Jz) (hj : Jz ≤ J) :
    GraphCost.Sharp n (angular e p J Jz) := by
  rw [←threshold_sharp] at h
  have ht := threshold_range hd (by norm_num) h.le
  simp only [GraphCost.Sharp,Torus.sixth]
  exact angular_limit e hn hd hp ht hz hj (by norm_num) ((exponent_lt_iff hd ht (by norm_num)).mpr h)

theorem angular_critical (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
    (hd : 0 < d) (hp : 0 ≤ p) (h : p ≤ nuSharp*d) (hz : 0 ≤ Jz) (hj : Jz ≤ J) :
    GraphCost.Critical n (angular e p J Jz) := by
  rw [←threshold_sharp] at h
  have ht := threshold_range hd (by norm_num) h
  obtain ⟨C,hC,hk⟩ := angular_scale e hd hp ht hz hj (by norm_num : (0:ℝ)<1/6)
    ((exponent_le_iff hd ht (by norm_num)).mpr h)
  refine ⟨C,hC,Eventually.of_forall fun k => ?_⟩
  rw [abs_of_pos (angular_pos _ _ _ _ _),Torus.sixth,div_le_iff₀
    (Real.rpow_pos_of_pos (size_pos _) _)]
  exact hk k

end Squeezing.GraphSpin.Sparse
