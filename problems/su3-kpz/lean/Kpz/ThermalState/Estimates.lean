import Kpz.ThermalState.Endpoints
import Kpz.ThermalState.Clustering

/-!
# Static estimates from the microscopic Hamiltonian

For an invariant nearest-neighbour Hamiltonian the finite spin means
vanish. The last correlation to bound has one discarded bond with
two spins on opposite sides of the physical cut. Its three centred
insertions span at least one quarter of the box. Together with the
endpoint and two-point estimates this proves all the static bounds
required in the thermal overlap identity.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

open Kpz.Experiment
variable {M β : ℝ}

namespace Buffer
variable (B : Buffer M)

/-- A coefficient for each generator in the ordered-pair contraction. -/
def outerCost (η : Bond d) (V : Rep G (Fin d)) (v : Fin N → ℝ) (a : Fin N) :=
  B.coeff * (2 * ‖η.h‖) * ‖adM (V.act v) (adM (V.T a) (V.act v))‖ * ‖V.T a‖

theorem outerCost_nonneg (η : Bond d) (V : Rep G (Fin d)) (v : Fin N → ℝ) (a : Fin N) :
    0 ≤ B.outerCost η V v a := by
  have hc := B.coeff_pos
  unfold outerCost
  positivity

end Buffer

theorem discarded_decay (he : η.h = toCfg h) (hi : Invariant V h)
    (B : Buffer M) (hβ : correctionBound η β ≤ M) (v : Fin N → ℝ)
    (n : ℕ) (j : Fin (edges n)) (hj : j ∈ (interior n)ᶜ) (a : Fin N)
    (x : Fin (edges n+1)) (hx : x ∈ Iio (cut n)) (y : Fin (edges n+1)) (hy : y ∈ Ici (cut n)) :
    ‖connected (chainH η n) β (chainBond η j) (pairTerm V v a x y)‖ ≤
      B.q * B.outerCost η V v a * B.rho^n := by
  let p := adM (V.act v) (adM (V.T a) (V.act v))
  have hg : n/64 = 0 ∨ min j.val (min x.val y.val) + 8*(n/64) + 6 ≤
      max j.val (max x.val y.val) := by
    simp only [mem_compl, interior, mem_between, innerLeft, innerRight, edges, margin] at hj
    simp only [mem_Iio, mem_Ici, Fin.lt_def, Fin.le_def, cut, middle, Fin.val_succ] at hx hy
    omega
  have h₁ := (around_bond η (n/64) j).center (chainH η n) β
  have h₂ : gibbs (chainH η n) β (loc x p) = 0 :=
    gibbs_loc_ad _ _ _ _ _ (invariant_conserves he hi v)
  have h₃ := gibbs_loc_basis he hi 0 y a β
  apply B.unweight (B.outerCost_nonneg η V v a)
  rw [← gibbs_centered_mul]
  refine (triple_decay B hβ h₁ (around_loc _ x p) (around_loc _ y (V.T a)) hg
    (zero_center _ _ _) h₂ h₃).trans ?_
  have hc := B.coeff_pos
  have hd := centered_bond_bound η β j
  have hx' := norm_loc_op_le x p
  have hy' := norm_loc_op_le y (V.T a)
  change B.coeff * ‖centered (chainH η n) β (chainBond η j)‖ * ‖loc x p‖ * ‖loc y (V.T a)‖ ≤
    B.coeff * (2 * ‖η.h‖) * ‖p‖ * ‖V.T a‖
  gcongr

/-- All the local estimates used in the static Yangian identities,
uniformly for inverse temperature in a compact interval. -/
theorem local_estimates (he : η.h = toCfg h) (hi : Invariant V h) (v : Fin N → ℝ) (T : ℝ) :
    ∃ K ρ, LocalEstimates V η v (spinCorrelation η (V.act v)) T K ρ := by
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η T)
  have hq := B.qpos
  have hc := B.coeff_pos
  have hp := B.pairConstant_nonneg (V.act v)
  have he' := B.endpoint_nonneg η (V.act v)
  let R := ∑ a, B.outerCost η V v a
  have hR : 0 ≤ R := sum_nonneg fun a _ => B.outerCost_nonneg η V v a
  have hb : 0 ≤ B.coeff * ‖V.act v‖^2 := by positivity
  let K := B.q * (B.coeff * ‖V.act v‖^2 + B.pairConstant (V.act v) + B.endpoint η (V.act v) + R)
  have hk₁ : B.q * (B.coeff * ‖V.act v‖^2) ≤ K :=
    mul_le_mul_of_nonneg_left (by linarith) hq.le
  have hk₂ : B.q * B.pairConstant (V.act v) ≤ K :=
    mul_le_mul_of_nonneg_left (by linarith) hq.le
  have hk₃ : B.q * B.endpoint η (V.act v) ≤ K :=
    mul_le_mul_of_nonneg_left (by linarith) hq.le
  have hk₄ (a : Fin N) : B.q * B.outerCost η V v a ≤ K := by
    have ha : B.outerCost η V v a ≤ R :=
      single_le_sum (f := B.outerCost η V v) (fun i _ => B.outerCost_nonneg η V v i) (mem_univ a)
    exact mul_le_mul_of_nonneg_left (by linarith) hq.le
  have hm {β : ℝ} (hβ : |β| ≤ T) : correctionBound η β ≤ correctionBound η T :=
    correctionBound_mono η (hβ.trans (le_abs_self _))
  have hz := zeroSpin_act he hi v
  refine ⟨K, B.rho, (mul_nonneg hq.le hb).trans hk₁, B.rho_pos.le, B.rho_lt, ?_, ?_, ?_, ?_, ?_⟩
  · intro β hβ z
    exact (pair_bulk B (hm hβ) (hz β) z).trans (mul_le_mul_of_nonneg_right hk₁
      (pow_nonneg B.rho_pos.le _))
  · intro β hβ n i j h₁ h₂
    exact (pair_error B (hm hβ) (hz β) (V.act_herm v) i j h₁ h₂).trans
      (mul_le_mul_of_nonneg_right hk₂ (pow_nonneg B.rho_pos.le _))
  · intro β hβ n j hj x _ u hu
    exact (interior_decay B (hm hβ) (hz β) hu n j hj x).trans
      (mul_le_mul_of_nonneg_right hk₃ (pow_nonneg B.rho_pos.le _))
  · intro β hβ n j hj a x hx y hy
    exact (discarded_decay he hi B (hm hβ) v n j hj a x hx y hy).trans
      (mul_le_mul_of_nonneg_right (hk₄ a) (pow_nonneg B.rho_pos.le _))
  · intro β hβ n u hu
    exact (boundary_decay B (hm hβ) (hz β) hu n).trans
      (mul_le_mul_of_nonneg_right hk₃ (pow_nonneg B.rho_pos.le _))

end Kpz.ThermalState
