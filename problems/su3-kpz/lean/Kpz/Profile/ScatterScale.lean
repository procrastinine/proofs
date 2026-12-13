import Kpz.Profile.ScatterRescale
import Kpz.Profile.ScatterMixed

/-!
# Homogeneity of the two mixed moments

Changing all physical widths and rapidities by the same factor does
not change the integer representation parameters if the observation
scale is adjusted inversely. Each of the two charge factors is then
multiplied by the common factor.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.Rows.Gate
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d ι : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {ν : α → Measure (Plane d)}
  [∀ i, IsProbabilityMeasure (ν i)] {s : α → RowLabel} {N B : ℝ}
  {R : ∀ i, Rectangle ι d N (s i)} {q : Matrix d d ℂ} {L M : List α}
  {T : (α → Plane d) → α → Plane d}

lemma rescaled_geometry (hB : 1 ≤ B) (hN : B ≤ N)
    (hu : ∀ i, (s i).r ≤ B) (hl : ∀ i, 1 ≤ B * (s i).r)
    (hg : ∀ i j, i ≠ j → 1 ≤ B * |(s j).v - (s i).v|) :
    Geometry (rescale (zero_lt_one.trans_le hB) ∘ s) (B ^ 2) (N * B) := by
  have hb := zero_lt_one.trans_le hB
  refine ⟨one_le_pow₀ hB, by rw [sq]; gcongr, fun i => (div_le_one hb).mpr (hu i), ?_, ?_⟩
  · intro i
    change 1 ≤ B ^ 2 * ((s i).r / B)
    rw [sq, mul_assoc, mul_div_cancel₀ _ hb.ne']
    exact hl i
  intro i j hij
  change 1 ≤ B ^ 2 * |(s j).v / B - (s i).v / B|
  rw [← sub_div, abs_div, abs_of_pos hb, sq, mul_assoc, mul_div_cancel₀ _ hb.ne']
  exact hg i j hij

lemma charge_rescaled (hB : 0 < B) (L : List α) (p : α → Plane d) :
    charge (rescale hB ∘ s) q L p = B⁻¹ * charge s q L p := by
  induction L with
  | nil => simp [charge]
  | cons i L ih =>
    change (s i).r / B * (trace (q * coord i p)).re + charge (rescale hB ∘ s) q L p =
      B⁻¹ * ((s i).r * (trace (q * coord i p)).re + charge s q L p)
    rw [ih]
    ring

lemma classicalMixed_rescaled (hB : 0 < B) :
    classicalMixed ν (rescale hB ∘ s) q L M T =
      (B : ℂ)⁻¹ ^ 2 * classicalMixed ν s q L M T := by
  have he (p : α → Plane d) :
      charge (rescale hB ∘ s) q L (T p) * charge (rescale hB ∘ s) q M p =
        B⁻¹ ^ 2 * (charge s q L (T p) * charge s q M p) := by
    rw [charge_rescaled, charge_rescaled]
    ring
  unfold classicalMixed
  simp_rw [he]
  rw [integral_const_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]

lemma contract_rescaled (hB : 0 < B) {l : RowLabel} (A : Rectangle ι d N l) (q : Matrix d d ℂ) :
    contract q (A.rescaled hB).Z = (B : ℂ)⁻¹ • contract q A.Z := by
  simp only [contract, Rectangle.rescaled, Matrix.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    smul_comm _ _ _

lemma quantumCharge_rescaled (hB : 0 < B) (L : List α) :
    quantumCharge (s := rescale hB ∘ s) (fun k => (R k).rescaled hB) q L =
      (B : ℂ)⁻¹ • quantumCharge R q L := by
  induction L with
  | nil => simp [quantumCharge]
  | cons k L ih =>
    change contract q ((R k).rescaled hB).Z +
      quantumCharge (s := rescale hB ∘ s) (fun k => (R k).rescaled hB) q L =
      (B : ℂ)⁻¹ • (contract q (R k).Z + quantumCharge R q L)
    rw [contract_rescaled, ih, smul_add]

lemma quantumMixed_rescaled (hB : 0 < B) (U : Matrix ι ι ℂ) :
    quantumMixed U
        (quantumCharge (s := rescale hB ∘ s) (fun k => (R k).rescaled hB) q L)
        (quantumCharge (s := rescale hB ∘ s) (fun k => (R k).rescaled hB) q M) =
      (B : ℂ)⁻¹ ^ 2 * quantumMixed U (quantumCharge R q L) (quantumCharge R q M) := by
  rw [quantumCharge_rescaled, quantumCharge_rescaled]
  simp only [quantumMixed, Matrix.mul_smul, Matrix.smul_mul, tauA_smul, sq, mul_assoc]

lemma compare_rescaled (hB : 1 ≤ B) (hN : B ≤ N) (U : Matrix ι ι ℂ)
    (h : ‖quantumMixed U
        (quantumCharge (s := rescale (zero_lt_one.trans_le hB) ∘ s)
          (fun k => (R k).rescaled (zero_lt_one.trans_le hB)) q L)
        (quantumCharge (s := rescale (zero_lt_one.trans_le hB) ∘ s)
          (fun k => (R k).rescaled (zero_lt_one.trans_le hB)) q M) -
        classicalMixed ν (rescale (zero_lt_one.trans_le hB) ∘ s) q L M T‖ ≤
      costConstant q / 2 * (1 + (Fintype.card α : ℝ)) ^ 14 * (B ^ 2) ^ 15 *
        (N * B) ^ (-(1 : ℝ) / 6)) :
    ‖quantumMixed U (quantumCharge R q L) (quantumCharge R q M) - classicalMixed ν s q L M T‖ ≤
      costConstant q / 2 * (1 + (Fintype.card α : ℝ)) ^ 14 * B ^ 32 * N ^ (-(1 : ℝ) / 6) := by
  have hb := zero_lt_one.trans_le hB
  have hn := hb.trans_le hN
  have hk := zero_le_one.trans (costConstant_one q)
  rw [quantumMixed_rescaled, classicalMixed_rescaled, ← mul_sub, norm_mul, norm_pow,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb, inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h
  have he : (N * B) ^ (-(1 : ℝ) / 6) ≤ N ^ (-(1 : ℝ) / 6) :=
    Real.rpow_le_rpow_of_nonpos hn (le_mul_of_one_le_right hn.le hB) (by norm_num)
  calc
    _ ≤ _ := h
    _ ≤ B ^ 2 * (costConstant q / 2 * (1 + (Fintype.card α : ℝ)) ^ 14 *
        (B ^ 2) ^ 15 * N ^ (-(1 : ℝ) / 6)) := by gcongr
    _ = _ := by ring

end Kpz.Profile.Scatter
