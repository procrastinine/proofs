import Kpz.YangianEnergy.SawCost

/-!
# Size of finite-volume insertions on the cell sequence

Bounds depend on the local charges and the chosen cell size. We
use a quadratic estimate for one observed current and a cubic
estimate for the seam term with its coefficient.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

open Periodic Cells
open scoped Matrix.Norms.L2Operator

namespace RationalSquare

variable {N d m n : ℕ} [NeZero d] [NeZero m] [NeZero n] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows}

theorem flow_norm (hc : width c ≤ m) (hn : 4 ≤ n) :
    ‖Q.flow (m*n) c‖ ≤ n * ‖(Q.localTerm hc).bond‖ := by
  rw [← reindex_norm (pack d m n), Q.flow_grouped hc hn]
  exact ring_norm _ _

theorem extensive_norm (v : Fin N → ℝ) (p : Probe) (hp : p.width ≤ m) (hn : 4 ≤ n) :
    ‖Q.extensive v (m*n) p‖ ≤ n * ‖(Q.probeTerm v p hp).bond‖ := by
  rw [← reindex_norm (pack d m n), Q.probe_grouped v p hp hn]
  exact ring_norm _ _

theorem read_norm (v : Fin N → ℝ) (p : Probe) (hp : p.width ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n], 4 ≤ n →
      ∀ j : Fin (m*n), ‖Q.read v p j‖ ≤ C * (n:ℝ)^2 := by
  cases p with
  | spin =>
    refine ⟨‖V.act v‖, norm_nonneg _, ?_⟩
    intro n _ hn j
    have he : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
    exact (Kpz.Experiment.norm_loc_op_le j _).trans
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ he))
  | current c =>
    change width c + 1 ≤ m at hp
    have hc : width c ≤ m := by omega
    let H := (Q.localTerm hc).bond
    let J := (Q.currentTerm hp v).bond
    refine ⟨‖J‖ + 4 * ‖H‖ * (‖V.act v‖ * m), by positivity, ?_⟩
    intro n _ hn j
    have he := cut_norm (fun i => Q.flowDensity_direction c i v) j
    rw [← Q.flow_density_sum] at he
    have ht : ‖totalCurrent (fun i : Fin (m*n) => Q.flowDensity i c) (V.act v)‖ ≤ n * ‖J‖ :=
      Q.extensive_norm v (.current c) hp hn
    have hf : ‖Q.flow (m*n) c‖ ≤ n * ‖H‖ := Q.flow_norm hc hn
    have h₁ : (n:ℝ) ≤ (n:ℝ)^2 := le_self_pow₀ (by exact_mod_cast NeZero.pos n) (by norm_num)
    refine he.trans ?_
    calc
      _ ≤ (n:ℝ)^2 * ‖J‖ + 4 * (n * ‖H‖) * (‖V.act v‖ * (m*n:ℕ)) := by
        exact add_le_add (ht.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))) (by gcongr)
      _ = _ := by push_cast; ring

theorem flux_norm (hc : width c + 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n], 4 ≤ n →
      ((m*n:ℕ):ℝ) * ‖Q.seamFlux (L := m*n) c‖ ≤ C * (n:ℝ)^3 := by
  have h : width c ≤ m := by omega
  let H := (Q.localTerm h).bond
  let W := (Q.localTerm ((width_shift c).trans hc)).bond
  refine ⟨‖W‖ + 4 * ‖Q.h8‖ * (m:ℝ)^2 * ‖H‖, by positivity, ?_⟩
  intro n _ hn
  have hl : 4 ≤ m*n := hn.trans (Nat.le_mul_of_pos_left n (NeZero.pos m))
  have hf : ‖Q.flow (m*n) c‖ ≤ n * ‖H‖ := Q.flow_norm h hn
  have hw : ‖Q.flow (m*n) (shift c)‖ ≤ n * ‖W‖ := Q.flow_norm ((width_shift c).trans hc) hn
  have he := Q.saw_flow hl (fit hc) 0
  have hb := norm_le_norm_sub_add (((m*n:ℕ):ℂ) • Q.seamFlux (L := m*n) c) (Q.flow (m*n) (shift c))
  rw [norm_sub_rev, ← he, norm_smul, Complex.norm_natCast, norm_smul,
    norm_neg, Complex.norm_I, one_mul, ad_apply] at hb
  have ht := (norm_comm_le (saw hl Q.h8 0) (Q.flow (m*n) c)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (saw_norm hl Q.h8 0)
      (by norm_num : (0:ℝ) ≤ 2)) hf (norm_nonneg _) (by positivity))
  have h₁ : (n:ℝ) ≤ (n:ℝ)^3 := le_self_pow₀ (by exact_mod_cast NeZero.pos n) (by norm_num)
  refine (hb.trans (add_le_add ht (hw.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))))).trans_eq ?_
  push_cast
  ring

end RationalSquare
end Kpz.Yangian
