import Kpz.ThermalState.Dual

/-!
# Exponential decay of the Gram matrix of dual spins

The functional represented by `dual` annihilates any operator away
from its site. Truncating the second dual spin just short of the first
site therefore bounds their inner product by the truncation error.
This gives summable Gram rows without a clustering estimate on the
underlying state.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
variable {d n : ℕ} [NeZero d]

variable (η : Bond d) (i : Fin (n+1)) (β : ℝ) (q : One d)

/-- Uniform bound on a dual spin, independent of the volume. -/
def dualBound := 2 * (d:ℝ) * ‖q‖ * localityFactor η β

theorem dualBound_nonneg : 0 ≤ dualBound η β q := by
  have hp := localityFactor_pos η β
  unfold dualBound
  positivity

theorem dualBound_pos (hq : q ≠ 0) : 0 < dualBound η β q := by
  have hp := localityFactor_pos η β
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  exact mul_pos (mul_pos (mul_pos (by norm_num) hd) (norm_pos_iff.mpr hq)) hp

theorem norm_dual_expansion (F : Fin d → Fin d → Matrix (Cfg d (n+1)) (Cfg d (n+1)) ℂ)
    (C : ℝ) (hc : 0 ≤ C) (hf : ∀ a b, ‖F a b‖ ≤ C) :
    ‖(d : ℂ)⁻¹ • ∑ a, ∑ b, F a b * loc i (eu b a) * loc i qᴴ‖ ≤ (d:ℝ) * C * ‖q‖ := by
  have hterm (a b : Fin d) :
      ‖F a b * loc i (eu b a) * loc i qᴴ‖ ≤ C * ‖q‖ := by
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) hc)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        ((Kpz.Experiment.norm_loc_op_le _ _).trans (norm_eu_le _ _))).trans (hf a b))
    · exact (Kpz.Experiment.norm_loc_op_le _ _).trans_eq (Matrix.l2_opNorm_conjTranspose _)
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (d:ℝ)⁻¹ * ∑ _a : Fin d, ∑ _b : Fin d, C * ‖q‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun a _ =>
        norm_sum_le_of_le _ fun b _ => hterm a b) (by positivity)
    _ = _ := by
      rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      field_simp

theorem norm_dual : ‖dual (η.HZ 0 (n+1)) i β q‖ ≤ dualBound η β q := by
  rw [dual_expansion]
  have hl := localityFactor_pos η β
  refine le_trans (norm_dual_expansion i q _ (2 * localityFactor η β) (by positivity) ?_) ?_
  · intro a b
    refine (norm_imaginary_loc η i β (eu a b)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hl.le (norm_eu_le a b)) (by norm_num)
  · unfold dualBound
    exact le_of_eq (by ring)

theorem norm_dual_trunc {r : ℕ} (hr : r ≤ n) :
    ‖dual (η.HZ 0 (n+1)) i β q - dual (nearH η i r) i β q‖ ≤ dualBound η β q * (1/2)^(r+1) := by
  rw [dual_expansion, dual_expansion, ← smul_sub, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← Matrix.sub_mul]
  have hl := localityFactor_pos η β
  refine le_trans (norm_dual_expansion i q _ (localityFactor η β * (1/2)^r) (by positivity) ?_) ?_
  · intro a b
    refine (norm_imaginary_loc_trunc η i β (eu a b) hr).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hl.le (norm_eu_le a b)) (by positivity)
  · unfold dualBound
    rw [pow_succ]
    exact le_of_eq (by ring)

/-- Dual spins of a state decorrelate exponentially as soon as each of them has local approximations with an exponentially
small error. One of the two dual spins is truncated, and the other one annihilates this truncation. -/
theorem gram_of_local {H : Matrix (Cfg d (n+1)) (Cfg d (n+1)) ℂ} (hH : Hᴴ = H) {β : ℝ} {q : One d} (hq : trace q = 0) {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ i, ‖dual H i β q‖ ≤ C)
    (hl : ∀ (j : Fin (n+1)) (r : ℕ), r ≤ n → ∃ D : Matrix (Cfg d (n+1)) (Cfg d (n+1)) ℂ, (∀ i, r < (offset j i).natAbs → (siteMU i).Comm D) ∧
      ‖dual H j β q - D‖ ≤ C * (1/2)^(r+1)) (i j : Fin (n+1)) :
    ‖gibbs H β (dual H i β q * (dual H j β q)ᴴ)‖ ≤ C ^ 2 * (1/2) ^ (offset i j).natAbs := by
  rw [sq, mul_assoc]
  by_cases hij : i = j
  · subst j
    rw [offset, sub_self, Int.natAbs_zero, pow_zero, mul_one]
    refine (norm_gibbs_le H _ β hH).trans ((norm_mul_le _ _).trans ?_)
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_mul (hd i) (hd i) (norm_nonneg _) hc
  let r := (offset i j).natAbs - 1
  have hr : r ≤ n := by unfold r offset; omega
  have he : (offset i j).natAbs = r+1 := by unfold r offset; omega
  have hfar : r < (offset j i).natAbs := by unfold r offset; omega
  obtain ⟨D,hD,hD'⟩ := hl j r hr
  have hz : gibbs H β (dual H i β q * Dᴴ) = 0 :=
    gibbs_dual_away H i β q hq (Kpz.Rows.Finite.comm_conjTranspose_of (siteMU_star i) (hD i hfar))
  have hsub : gibbs H β (dual H i β q * (dual H j β q)ᴴ) =
      gibbs H β (dual H i β q * (dual H j β q - D)ᴴ) := by
    rw [conjTranspose_sub, Matrix.mul_sub, gibbs_sub, hz, sub_zero]
  rw [hsub, he]
  refine (norm_gibbs_le H _ β hH).trans ((norm_mul_le _ _).trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose]
  exact mul_le_mul (hd i) hD' (norm_nonneg _) hc

/-- Exponential decay of the pairing of two dual spins, uniformly in the volume. -/
theorem dual_gram (hq : trace q = 0) (j : Fin (n+1)) :
    ‖gibbs (η.HZ 0 (n+1)) β (dual (η.HZ 0 (n+1)) i β q * (dual (η.HZ 0 (n+1)) j β q)ᴴ)‖ ≤
      dualBound η β q ^ 2 * (1/2) ^ (offset i j).natAbs := by
  refine gram_of_local (η.HZ_conjTranspose _ _) hq (dualBound_nonneg η β q) (fun i => norm_dual η i β q) (fun j r hr => ?_) i j
  refine ⟨dual (nearH η j r) j β q, fun i hi => ?_, norm_dual_trunc η j β q hr⟩
  refine dual_away _ j β q ?_ (nearH_away η j hi)
  rintro rfl
  simp [offset] at hi

end Kpz.ThermalState
