import Kpz.ThermalCorrected.ListResolvent

/-!
# A strict gap in the absolute transfer weights

The first approximation to the transfer through a cell is one
minus a multiple of its spin variance. Long cells may reverse
its sign. A quadratic majorant for the absolute value charges
these sign changes to the second moment of the variance. All
other connected components enter through the absolute error.
-/

noncomputable section

open Finset Filter MeasureTheory
open scoped Topology

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {I J : Type} {n : ℕ} {ρ σ : ℝ}

variable {p V : I → ℝ} {f : I → ℂ} {x χ K E : ℝ}

lemma absolute_linear (x : ℝ) : |1-x| ≤ 1-x+x^2/2 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x-2)]

theorem absolute_gap (hp : ∀ i, 0 ≤ p i) (hm : HasSum p 1)
    (hv : HasSum (fun i => p i * V i) χ) (hk : HasSum (fun i => p i * (V i)^2) K)
    (hr : HasSum (fun i => ‖f i - (↑(p i * (1-x*V i)):ℂ)‖) E) :
    Summable (fun i => ‖f i‖) ∧
    (∑' i, ‖f i‖) ≤ 1-x*χ+x^2/2*K+E ∧
    ‖(∑' i, f i) - (↑(1-x*χ):ℂ)‖ ≤ E := by
  let g i := p i * (1-x*V i)
  have h₁ : HasSum g (1-x*χ) :=
    (hm.sub (hv.mul_left x)).congr_fun fun i => by unfold g; ring
  have h₂ : HasSum (fun i => g i + x^2/2*(p i*(V i)^2) + ‖f i - (g i:ℂ)‖)
      (1-x*χ+x^2/2*K+E) := (h₁.add (hk.mul_left (x^2/2))).add hr
  have he (i : I) : ‖f i‖ ≤ g i + x^2/2*(p i*(V i)^2) + ‖f i - (g i:ℂ)‖ := by
    refine (norm_le_norm_sub_add (f i) (g i:ℂ)).trans ?_
    rw [add_comm (‖f i-_‖),Complex.norm_real,Real.norm_eq_abs]
    apply add_le_add_left
    unfold g
    rw [abs_mul,abs_of_nonneg (hp _)]
    exact (mul_le_mul_of_nonneg_left (absolute_linear _) (hp i)).trans_eq (by ring)
  have hs := h₂.summable.of_nonneg_of_le (fun i => norm_nonneg _) he
  refine ⟨hs,(hs.tsum_le_tsum he h₂.summable).trans_eq h₂.tsum_eq,?_⟩
  rw [← (Complex.hasSum_ofReal.mpr h₁).tsum_eq,
    ← hs.of_norm.tsum_sub (Complex.hasSum_ofReal.mpr h₁).summable]
  exact (norm_tsum_le_tsum_norm hr.summable).trans_eq hr.tsum_eq

theorem contraction (hp : ∀ i, 0 ≤ p i) (hm : HasSum p 1)
    (hv : HasSum (fun i => p i * V i) χ) (hk : HasSum (fun i => p i * (V i)^2) K)
    (hr : HasSum (fun i => ‖f i - (↑(p i * (1-x*V i)):ℂ)‖) E)
    (hχ : 0 < x*χ) (hE : x^2/2*K+E ≤ x*χ/2) :
    (∑' i, ‖f i‖) ≤ 1-x*χ/2 ∧
    Summable (fun w => ‖weight f w‖) ∧
    ∑' w, ‖weight f w‖ ≤ 2/(x*χ) := by
  obtain ⟨hs,hg,_⟩ := absolute_gap hp hm hv hk hr
  have hg' : (∑' i, ‖f i‖) ≤ 1-x*χ/2 := by linarith
  have hz := absolute_series hs.hasSum (by linarith)
  refine ⟨hg',hz.summable,?_⟩
  rw [hz.tsum_eq,← one_div,div_le_div_iff₀ (by linarith) hχ]
  linarith

end Kpz.ThermalTransport.FiniteRow.Renewal

