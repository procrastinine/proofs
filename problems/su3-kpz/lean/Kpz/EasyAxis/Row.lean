import Kpz.EasyAxis.Setting
import Kpz.EasyAxis.Spectrum
import Kpz.ZeroMomentum.Channel

/-!
# The rows of the XXZ chain and the current weight

With `W = w_s² + sin²θ` and the moments `M_n = ⟨f₁, N^n f₁⟩` of the one-site channel put

`G_s(θ) = (2/3) sinh η |sin 2θ| s(s+2)/W`,  `H_s(θ)² = 4(M_0 + 2 Σ_{n≥1} M_n)`.

The second expression is `4⟨f₁, (1+N)(1-N)⁻¹ f₁⟩`.

* `rows`: the rows of the gates `R_θ` satisfy the assumptions of `ChannelRow`.
* `row_zero`: `G_s(θ) ≤ H_s(θ) I_0([-h,h])^{1/2} + ∫_{|ω|≥h} dI_0/|ω|` for every `s`, `θ` and `h > 0`
  (xxz:lem:row).
* `row_floor`: the lower bound for the first moment at every wavevector which these rows give.
-/

noncomputable section

open Matrix Finset MeasureTheory Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.EasyAxis

open Kpz.CurrentBound Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.Fibre Kpz.ZeroMomentum

variable {η : ℝ} (s : ℕ)

/-- The current overlap `G_s(θ)`. -/
def rowCurrent (η : ℝ) (s : ℕ) (θ : ℝ) : ℝ :=
  2 / 3 * Real.sinh η * |Real.sin (2 * θ)| * (s * (s + 2)) / weight η s θ

/-- The square of the charge defect, `H_s(θ)²`. -/
def rowDefect (η : ℝ) (s : ℕ) (θ : ℝ) : ℝ :=
  4 * (moment η s (weight η s θ) 0 + 2 * ∑' n : ℕ, moment η s (weight η s θ) (n + 1))

lemma rowCurrent_nonneg (hη : 0 < η) (θ : ℝ) : 0 ≤ rowCurrent η s θ :=
  div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.2 hη.le))
    (abs_nonneg _)) (by positivity)) (weight_pos s hη θ).le

/-- The spectral data of the channel, with the properties of the rows of the gate `R_θ`. -/
structure RowData (hη : 0 < η) (θ : ℝ) {κ : Type} [Fintype κ] (ν p : κ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  sum : ∑ i, p i = s * (s + 2) / 12
  gap : ∀ i, Real.sinh η ^ 2 / weight η s θ ≤ 1 - ν i
  bottom : ∀ i, 1 - 2 * width η s ^ 2 / weight η s θ ≤ ν i
  defect : rowDefect η s θ = 4 * ∑ i, p i * ((1 + ν i) / (1 - ν i))
  row : ChannelRow (gate s hη θ) (bond η) (dia s fun k => (pos s k : ℂ)) charge ν
    (fun i => p i * (1 - ν i))
    ((-(2 * Real.sinh η * Real.sin (2 * θ) / weight η s θ) : ℝ) : ℂ)

/-- **The rows of the XXZ chain** (xxz:lem:rows, xxz:lem:channel, xxz:lem:charge-row). -/
theorem rows (hη : 0 < η) {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    ∃ (κ : Type) (_ : Fintype κ) (ν p : κ → ℝ), RowData s hη θ ν p := by
  have hW := weight_pos s hη θ
  obtain ⟨κ, hκ, ν, p, hp, hsum, hlt, hgap, hbot, hmom⟩ := spectral_data s hη hW
  have hν : ∀ i, |ν i| < 1 := fun i => by
    refine abs_lt.2 ⟨?_, by linarith [hlt i]⟩
    refine lt_of_lt_of_le ?_ (hbot i)
    have h1 : 2 * width η s ^ 2 / weight η s θ < 2 := by
      rw [div_lt_iff₀ hW]
      unfold weight
      nlinarith [sq_pos_of_ne_zero hθ]
    linarith
  have hov : ∀ n : ℕ, overlap η s (weight η s θ) ((step η s (weight η s θ))^[n] (pos s))
      = ∑ i, p i * (1 - ν i) * ν i ^ n := fun n => by
    rw [overlap_moment, hmom, hmom, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨κ, hκ, ν, p, hp, hsum, hgap, hbot, ?_, ?_⟩
  · have h1 : ∀ i, HasSum (fun n : ℕ => p i * ν i ^ (n + 1)) (p i * (ν i * (1 - ν i)⁻¹)) := fun i => by
      have h := ((hasSum_geometric_of_abs_lt_one (hν i)).mul_left (ν i)).mul_left (p i)
      refine h.congr_fun fun n => ?_
      rw [pow_succ']
    have h2 : HasSum (fun n : ℕ => moment η s (weight η s θ) (n + 1))
        (∑ i, p i * (ν i * (1 - ν i)⁻¹)) := by
      simp only [hmom]; exact hasSum_sum fun i _ => h1 i
    unfold rowDefect
    rw [h2.tsum_eq, hmom, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hlt i).ne'
    field_simp
    ring
  · refine ⟨⟨_, _, drift s hη θ⟩, gate_comm s hη θ, hν, fun i => mul_nonneg (hp i) (hlt i).le,
      fun n => ?_, fun n => ?_⟩
    · rw [channel_iterate_dia, charge_overlap, hov]; push_cast; rfl
    · rw [channel_iterate_dia, current_overlap, hov]; push_cast; rfl

namespace RowData

variable {s} {hη : 0 < η} {θ : ℝ} {κ : Type} [Fintype κ] {ν p : κ → ℝ} (X : RowData s hη θ ν p)

include X

lemma lt_one (i : κ) : 0 < 1 - ν i :=
  (div_pos (pow_pos (Real.sinh_pos_iff.2 hη) 2) (weight_pos s hη θ)).trans_le (X.gap i)

lemma flux_zero : ChannelRow.flux charge ν (fun i => p i * (1 - ν i))
    ((-(2 * Real.sinh η * Real.sin (2 * θ) / weight η s θ) : ℝ) : ℂ) 0 = rowCurrent η s θ := by
  have hW := weight_pos s hη θ
  rw [ChannelRow.flux_zero X.row.radius X.row.nonneg, chi_charge,
    Finset.sum_congr rfl fun i _ => mul_div_cancel_right₀ (p i) (X.lt_one i).ne', X.sum,
    Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_mul,
    abs_of_pos (Real.sinh_pos_iff.2 hη), abs_of_pos hW, abs_two]
  unfold rowCurrent
  ring

lemma defect_zero : ChannelRow.defect charge ν (fun i => p i * (1 - ν i)) 0 = rowDefect η s θ := by
  rw [ChannelRow.defect_zero, chi_charge, X.defect]
  norm_num
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (X.lt_one i).ne'
  field_simp

end RowData

lemma iota_pos (η : ℝ) : 0 < (bond η).iota charge := by rw [bond_iota]; norm_num

/-- **The row inequality at zero wavevector** (xxz:lem:row). -/
theorem row_zero (hη : 0 < η) (θ : ℝ) {h : ℝ} (hh : 0 < h) :
    rowCurrent η s θ ≤ Real.sqrt (rowDefect η s θ)
        * Real.sqrt (((bond η).Ik charge 0 (Set.Icc (-h) h)).toReal)
      + ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂((bond η).Ik charge 0) := by
  by_cases hθ : Real.sin θ = 0
  · have h0 : rowCurrent η s θ = 0 := by
      unfold rowCurrent; rw [Real.sin_two_mul, hθ]; simp
    rw [h0]
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (integral_nonneg fun ω => inv_nonneg.2 (abs_nonneg ω))
  · obtain ⟨κ, _, ν, p, X⟩ := rows s hη hθ
    have h1 := X.row.row (bond_reflection η) (bond_conserves η) charge_herm charge_ne_zero
      charge_trace (iota_pos η) 0 hh
    rwa [X.flux_zero, X.defect_zero] at h1

end Kpz.EasyAxis
