import Kpz.ThermalCorrected.ClusterMoment

/-!
# Summation of the connected errors

For up to two joins we use the first terms of the analytic expansion.
From the third join onwards the product bound suffices. The same
exponential moment controls both contributions, with or without a
polynomial factor for the positions of the marks.
-/

noncomputable section
open Finset Filter Topology Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {m n : ℕ} {q r : ℝ}

namespace Cluster

variable {L : Law}

variable (R : Rates L m) {B C D a s : ℝ}


def envelope (w : Cluster m) :=
  R.q^(links w) * Real.exp (R.c*size w) * (size w:ℝ)^2

def bound (j : ℕ) := ∑' w : Cluster m, mass L w * envelope R w * (size w:ℝ)^j

theorem weighted (j : ℕ) : HasSum
    (fun w : Cluster m => mass L w * envelope R w * (size w:ℝ)^j) (bound R j) := by
  apply Summable.hasSum
  refine (R.moment (2+j)).congr fun w => ?_
  rw [envelope,pow_add]
  ring

lemma envelope_lower (w : Cluster m) : R.q^(links w) ≤ envelope R w := by
  have hs : (1:ℝ) ≤ size w := by exact_mod_cast lower w
  have hq := R.pos
  have ht := R.tilt
  exact le_trans (le_mul_of_one_le_right (pow_nonneg hq.le _)
    (Real.one_le_exp_iff.mpr (show 0 ≤ R.c*size w by positivity)))
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs))

lemma envelope_pos (w : Cluster m) : 0 < envelope R w :=
  lt_of_lt_of_le (pow_pos R.pos _) (envelope_lower R w)

lemma bound_nonneg (j : ℕ) : 0 ≤ bound R j := by
  refine tsum_nonneg fun w => ?_
  exact mul_nonneg (mul_nonneg (nonnegative L w) (envelope_pos R w).le) (by positivity)

lemma few (w : Cluster m) (hw : links w ≤ 2) :
    2^links w * (Real.exp (R.c*size w) * (size w:ℝ)^2) ≤
      envelope R w * (2/R.q)^2 := by
  have hq := R.pos
  have hr : 1 ≤ 2 / R.q := (one_le_div hq).mpr (by linarith [R.small])
  calc
    _ = envelope R w * (2/R.q)^links w := by
      unfold envelope
      rw [div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hw) (envelope_pos R w).le

lemma many (w : Cluster m) (hw : 3 ≤ links w)
    (hB : 0 ≤ B) (hs : 0 < s) (hb : B/R.q ≤ s) :
    (B/s)^links w ≤ envelope R w * (B/R.q)^3/s^3 := by
  have hq := R.pos
  have hr : B/R.q/s ≤ 1 := (div_le_one hs).mpr hb
  calc
    _ = R.q^(links w) * (B/R.q/s)^links w := by
      rw [← mul_pow]
      congr 1
      field_simp
    _ ≤ envelope R w * (B/R.q/s)^3 := mul_le_mul (envelope_lower R w)
      (pow_le_pow_of_le_one (by positivity) hr hw) (by positivity) (envelope_pos R w).le
    _ = _ := by rw [div_pow,mul_div_assoc]

/-- One group of cells is controlled by its envelope. -/
theorem dominated {z : ℂ} (w : Cluster m) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hs : 0 < s) (hb : B/R.q ≤ s)
    (hf : links w ≤ 2 → ‖z‖ ≤ 2^links w * (Real.exp (R.c*size w) * (size w:ℝ)^2) * C)
    (hg : 3 ≤ links w → ‖z‖ ≤ (B/s)^links w * D) :
    ‖z‖ ≤ envelope R w * ((2/R.q)^2*C + (B/R.q)^3/s^3*D) := by
  have hq := R.pos
  rcases le_or_gt (links w) 2 with hw|hw
  · refine (hf hw).trans ((mul_le_mul_of_nonneg_right (few R w hw) hC).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (envelope_pos R w).le
  · refine (hg hw).trans ((mul_le_mul_of_nonneg_right (many R w hw hB hs hb) hD).trans ?_)
    rw [mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (envelope_pos R w).le

theorem estimate {X : Cluster m → ℂ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hs : 0 < s) (hb : B/R.q ≤ s)
    (hf : ∀ w, links w ≤ 2 → ‖X w‖ ≤
      2^links w * (Real.exp (R.c*size w) * (size w:ℝ)^2) * C)
    (hg : ∀ w, 3 ≤ links w → ‖X w‖ ≤ (B/s)^links w * D)
    (j : ℕ) :
    let K := bound R j * ((2/R.q)^2*C + (B/R.q)^3/s^3*D)
    Summable (fun w => mass L w * ‖X w‖ * (size w:ℝ)^j) ∧
      (∑' w, mass L w * ‖X w‖ * (size w:ℝ)^j) ≤ K := by
  let E := (2/R.q)^2*C + (B/R.q)^3/s^3*D
  have he := (weighted R j).mul_right E
  have h (w : Cluster m) : ‖X w‖ ≤ envelope R w * E :=
    dominated R w hC hD hB hs hb (hf w) (hg w)
  have ht (w : Cluster m) : mass L w * ‖X w‖ * (size w:ℝ)^j ≤
      mass L w * envelope R w * (size w:ℝ)^j * E :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h w) (nonnegative L w))
      (by positivity)).trans_eq (by ring)
  have hs' := he.summable.of_nonneg_of_le
    (fun w => mul_nonneg (mul_nonneg (nonnegative L w) (norm_nonneg _)) (by positivity)) ht
  exact ⟨hs',(hs'.tsum_le_tsum ht he.summable).trans_eq he.tsum_eq⟩

end Cluster

end Kpz.ThermalTransport.FiniteRow.Renewal
