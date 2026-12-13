module

public import Quench.Potts.Contact.High

/-!
# Uniform slack in a comparison of four lengths
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Contact

open Real ThermalTest

variable {a b d r x y : ℝ}

/-- For lengths k, 1/k, k² and 1/k² times the circumference,
divide out the common weight at the shortest length. -/
def test (b f g u v : ℝ) :=
  0.9996*b^3*f - b*g - 0.44*b^4*u + 0.44*v

def residual (b x : ℝ) :=
  test b (exp (-(37/48)*x)) (exp (-(3/16)*x)) (exp (-(175/144)*x)) 1

theorem gap_lt (hb : Range b) (x : ℝ) : gap b x < residual b x := by
  have hp : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
  unfold gap residual test
  linarith only [show 0 < b^3 * exp (-(37/48)*x) by positivity]

theorem sign (hb : Range b) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ x : ℝ,
      |x-(-(2*π/15))| ≤ δ ∨ |x-2*π/15| ≤ δ ∨ 4.6 ≤ x →
      ε ≤ residual b x := by
  let A := 2*π/15
  have hm : 0 < residual b (-A) := (vacuum hb).trans_lt (gap_lt hb _)
  have hp : 0 < residual b A := (first hb).trans_lt (gap_lt hb _)
  obtain ⟨ε,he,he'⟩ := exists_between (lt_min hm (lt_min hp (show (0:ℝ) < 0.002 by norm_num)))
  have hc : Continuous (residual b) := by unfold residual test; fun_prop
  obtain ⟨r,hr,h₁⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hc.tendsto (-A)).eventually (lt_mem_nhds (lt_min_iff.mp he').1))
  obtain ⟨s,hs,h₂⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hc.tendsto A).eventually (lt_mem_nhds (lt_min_iff.mp (lt_min_iff.mp he').2).1))
  refine ⟨ε,min r s,he,lt_min hr hs,?_⟩
  intro x hx
  rcases hx with hx|hx|hx
  · exact le_of_lt (h₁ (show x ∈ Metric.closedBall (-A) r by
      rw [Metric.mem_closedBall,Real.dist_eq];exact hx.trans (min_le_left _ _)))
  · exact le_of_lt (h₂ (show x ∈ Metric.closedBall A s by
      rw [Metric.mem_closedBall,Real.dist_eq];exact hx.trans (min_le_right _ _)))
  exact (lt_min_iff.mp (lt_min_iff.mp he').2).2.le.trans ((high hb hx).trans (gap_lt hb _).le)

theorem robust (hb : Range b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x f g u : ℝ,
      |x-(-(2*π/15))| ≤ δ ∨ |x-2*π/15| ≤ δ ∨ 4.6 ≤ x →
      |f - exp (-(37/48)*x)| ≤ δ → |g - exp (-(3/16)*x)| ≤ δ →
      |u - exp (-(175/144)*x)| ≤ δ → 0 ≤ test b f g u 1 := by
  obtain ⟨ε,r,he,hr,h⟩ := sign hb
  have hp : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
  let B := 0.9996*b^3 + b + 0.44*b^4
  have hp' : 0 < B := by unfold B; positivity
  let δ := min r (ε/B)
  have he' : δ*B ≤ ε := (le_div_iff₀ hp').mp (min_le_right _ _)
  have hd : δ ≤ r := min_le_left _ _
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro x f g u hx hf hg hu
  have hh := h x (hx.imp (fun h => h.trans hd) fun h => h.imp_left fun h => h.trans hd)
  unfold residual test at hh
  unfold B at he'
  unfold test
  linarith only [he',hh,
    mul_le_mul_of_nonneg_left (abs_le.mp hf).1 (show 0 ≤ 0.9996*b^3 by positivity),
    mul_le_mul_of_nonneg_left (abs_le.mp hg).2 hp.le,
    mul_le_mul_of_nonneg_left (abs_le.mp hu).2 (show 0 ≤ 0.44*b^4 by positivity)]

end Quench.Potts.Contact
end
