import Kpz.ThermalRegister.CurrentResolvent
import Kpz.ThermalCurrent.Early

/-!
# Error in the final-block source

Subtracting the bare spin before taking norms controls a partial
sweep by its length. The frequency correction costs one extra
factor of the spin norm, offset by the small wavenumber.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}
open Kpz.Profile (normalizedHS normalizedHS_nonneg)
open Kpz.ThermalCurrent.Quadratic
variable {s : ℕ} {h₀ u : ℝ} {W : Obs d n} {P : Quadratic V α s h₀}
    {Q ρ : Mat α} {L : Law} {z : ℂ}


open ScalarBlock

variable [Nonempty α] {R : Gate α d} {q : One d}
    (hR : Commute R.R (auxHom α (Fin d) Q + siteHom α (Fin d) q))

include hR

lemma piece_difference (η : Bond d) (β : ℝ) (j n : ℕ) (hj : n ≤ j+1) :
    ‖piece η β R Q j n - Q‖ ≤ n * (2 * ‖q‖) := by
  have hp := marginal_nonnegative (state_positive η β j) (by omega : 0+n ≤ j+1)
  have hn := marginal_normalized (state_normalized η β j) (by omega : 0+n ≤ j+1)
  have he := (contract_norm hp hn (registerSweep R Q n - auxHom α _ Q)).trans
    ((sweep_cost _ _ _).trans (mul_le_mul_of_nonneg_left (vertex_cost_le hR) (Nat.cast_nonneg n)))
  rw [map_sub,contract_aux,hn,one_smul] at he
  exact he

lemma incoming_difference (η : Bond d) (β : ℝ) (L : Law) (n : ℕ) :
    ‖incoming η β L R Q n - (L.survival n:ℂ) • Q‖ ≤ L.survival n * (n * (2 * ‖q‖)) := by
  have hu := (incoming_sum η β L R Q n).sub ((Complex.ofRealCLM.hasSum (tail_mass L n)).smul_const Q)
  refine hu.norm_le_of_bounded ((tail_mass L n).mul_right (n * (2 * ‖q‖))) fun j => ?_
  rw [Complex.ofRealCLM_apply,← smul_sub,norm_smul,Complex.norm_of_nonneg (L.wpos _).le]
  exact mul_le_mul_of_nonneg_left (piece_difference hR η β _ _ (by omega)) (L.wpos _).le

lemma phased_source (η : Bond d) (β : ℝ) (L : Law) (k : ℝ) (n : ℕ) :
    ‖ph k 1 ^ n • incoming η β L R Q n - (L.survival n:ℂ) • Q‖ ≤
      (2 * ‖q‖ + |k| * ‖Q‖) * (L.survival n * (n:ℝ)^2) := by
  have hl := L.survival_nonneg n
  have hn : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  have hx : ‖(ph k 1 ^ n - 1) • incoming η β L R Q n‖ ≤ |k| * n * (L.survival n * ‖Q‖) := by
    rw [norm_smul,norm_sub_rev]
    exact mul_le_mul (phase_bound k n) (incoming_norm η β L R Q n) (norm_nonneg _) (by positivity)
  have hh := (norm_add_le ..).trans (add_le_add hx (incoming_difference hR η β L n))
  rw [sub_smul,one_smul,← add_sub_assoc,sub_add_cancel] at hh
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hn hl)
    (by positivity : 0 ≤ 2 * ‖q‖ + |k| * ‖Q‖)))
  exact le_of_eq (by ring)

theorem source_difference (η : Bond d) (β : ℝ) (L : Law) (k : ℝ) :
    ‖inputSeries η β L R Q (ph k 1) - ((L.c⁻¹:ℝ):ℂ) • Q‖ ≤
      (2 * ‖q‖ + |k| * ‖Q‖) * tailCost L := by
  have hs := (summable_phase (norm_ph k 1).le (incoming_bound η β L R Q).1).1.of_norm
  have h₀ := (Complex.ofRealCLM.hasSum (length_mass L)).smul_const Q
  exact (hs.hasSum.sub h₀).norm_le_of_bounded
    ((residual_second L).hasSum.mul_left _) (phased_source hR η β L k)

omit hR

def spinCost (V : Rep G (Fin d)) (h₀ : ℝ) (v : Fin N → ℝ) :=
  ∑ a, |v a| * (‖V.T‖ / V.cT * Quadratic.size h₀)

omit [NeZero d] in
lemma spinCost_nonneg (hv : 0 < V.cT) (h₀ : ℝ) (v : Fin N → ℝ) :
    0 ≤ spinCost V h₀ v := by
  unfold spinCost Quadratic.size
  positivity

lemma generator_norm (hv : 0 < V.cT) (P : Quadratic V α s h₀) (hs : 1 ≤ s) (v : Fin N → ℝ) :
    ‖generator P v‖ ≤ s * spinCost V h₀ v := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  rw [generator,spinCost,Finset.mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun a _ => ?_)
  have he : ‖(s:ℂ)⁻¹ • P.T a‖ ≤ ‖V.T‖ / V.cT * Quadratic.size h₀ := P.norm_letter hv hs false a
  rw [norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hs'] at he
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_left_comm (s:ℝ)]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

theorem source_estimate {b : ℕ} [NeZero b] {V : Rep G (Fin b)} (η : Bond d) (β : ℝ) (L : Law)
    (hv : 0 < V.cT) (P : Quadratic V α s h₀) (hs : 1 ≤ s)
    {k : ℝ} (hk : |k| * s ≤ 1) (v : Fin N → ℝ)
    (hrot : Commute R.R (auxHom α _ (generator P v) + siteHom α _ q)) :
    ‖inputSeries η β L R (generator P v) (ph k 1) -
      ((L.c⁻¹:ℝ):ℂ) • generator P v‖ ≤
      (2 * ‖q‖ + spinCost V h₀ v) * tailCost L := by
  refine (source_difference hrot η β L k).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (tailCost_nonneg L))
  refine (mul_le_mul_of_nonneg_left (generator_norm hv P hs v) (abs_nonneg k)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (spinCost_nonneg hv h₀ v) hk

end Kpz.ThermalRegister.Response
