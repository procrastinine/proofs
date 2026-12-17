import Kpz.ThermalState.MarkCarrier
import Kpz.ThermalState.BlockRecurrence

/-!
# A cut in an interval with a free suffix

Before the marked blocks the current is orthogonal to the cut.
Inside them, its response is an arbitrary local coefficient.
Starting at their right endpoint, only a scalar multiple of the
response in the independent free suffix remains.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
open Kpz.Rows Kpz.Experiment
variable {N d n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

open Kpz.ThermalCurrent

namespace Mark
variable (η : Bond d) (β : ℝ) (F : ∀ j, Obs d j →ₗ[ℂ] ℂ)
    (A : Mark → ℂ) (B : Mark → ℤ → ℂ) (r : ℕ) (m : Mark) (n : ℤ)

/-- The finite interval has r spins strictly after the observed bond. -/
def response := Law.sample A B
  (fun j => F j (marginal 0 j (freeState η β (r-right m)))) m n

theorem response_before (hn : n < -(left m:ℤ)) : response η β F A B r m n = 0 := by
  have h : n < endpoint m := by unfold endpoint; omega
  simp [response, Law.sample, short, delayed, not_le.mpr hn, not_le.mpr h]

theorem response_early (hl : -(left m:ℤ) ≤ n) (hr : n < endpoint m) :
    response η β F A B r m n = B m n := by
  simp [response, Law.sample, short, delayed, hl, hr, not_le.mpr hr]

theorem response_after (hn : endpoint m ≤ n) :
    response η β F A B r m n = A m *
        F (n-endpoint m).toNat (marginal 0 (n-endpoint m).toNat (freeState η β (r-right m))) := by
  simp [response, Law.sample, short, delayed, not_lt.mpr hn, hn]

theorem response_tendsto :
    Tendsto (fun j => response η β F A B j m n) atTop
      (𝓝 (Law.sample A B (output η β F) m n)) := by
  simp only [response, Law.sample, delayed]
  by_cases hn : endpoint m ≤ n
  · simp only [ite_eq_left hn]
    exact tendsto_const_nhds.add (((output_tendsto η β F _).comp
      (tendsto_sub_atTop_nat (right m))).const_mul (A m))
  · simp only [ite_eq_right hn]
    exact tendsto_const_nhds

end Mark

namespace Mark
variable {C D : ℝ} {k p : ℕ} {A : Mark → ℂ} {B : Mark → ℤ → ℂ}

theorem response_bound (he : η.h = toCfg h) (hi : Invariant V h) (β : ℝ)
    (F : ∀ j, Obs d j →ₗ[ℂ] ℂ) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (ha : ∀ m, ‖A m‖ ≤ C * (width m:ℝ)^k)
    (hb : ∀ m n, -(left m:ℤ) ≤ n → n < endpoint m → ‖B m n‖ ≤ D * (width m:ℝ)^p)
    (hf : ∀ j (Q : Obs d j), 0 ≤ Q → ntr Q = 1 → SpinInvariant V Q → ‖F j Q‖ ≤ 1)
    {r : ℕ} {n : ℤ} (hn : n ≤ (r:ℤ)+1) (m : Mark) :
    ‖response η β F A B r m n‖ ≤ (C+D) * (width m:ℝ)^(k+p) := by
  have hw : 1 ≤ (width m:ℝ) := by exact_mod_cast (show 1 ≤ width m by unfold width; omega)
  by_cases hl : n < -(left m:ℤ)
  · rw [response_before _ _ _ _ _ _ _ _ hl, norm_zero]
    positivity
  by_cases hr : n < endpoint m
  · rw [response_early _ _ _ _ _ _ _ _ (not_lt.mp hl) hr]
    exact (hb m n (not_lt.mp hl) hr).trans
      (mul_le_mul (le_add_of_nonneg_left hc) (pow_le_pow_right₀ hw (by omega))
        (by positivity) (add_nonneg hc hd))
  have hj : 0+(n-endpoint m).toNat ≤ r-right m := by unfold endpoint at *; omega
  have hb' := hf _ _ (marginal_nonnegative (freeState_nonnegative η β _) hj)
    (marginal_normalized (freeState_normalized η β _) hj) (free_marginal_invariant he hi β hj)
  rw [response_after _ _ _ _ _ _ _ _ (not_lt.mp hr), norm_mul]
  exact ((mul_le_of_le_one_right (norm_nonneg _) hb').trans (ha m)).trans
    (mul_le_mul (le_add_of_nonneg_right hd) (pow_le_pow_right₀ hw (by omega))
      (by positivity) (add_nonneg hc hd))

end Mark
end Kpz.ThermalState.Block
