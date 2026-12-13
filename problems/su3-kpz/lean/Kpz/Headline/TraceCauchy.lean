import Kpz.Headline.TraceNeighbour

/-!
# A Cauchy estimate down to arbitrarily fine widths

Summing the norm losses gives a bound independent of the ratio of
the two widths. The same comparison applies to either derivative
and any fixed linear combination of them.
-/

noncomputable section

open Real Matrix Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
  {d : ℕ} [NeZero d] {q Q : Matrix (Fin d) (Fin d) ℂ}
  {F G : Ω → Fin (d-1) → ℝ × ℝ → ℂ}

open Angular.RankOne

variable {C : Cutoff} {L K u v x t : ℝ}

def cumulative (K : ℝ) := K / (1 - 2^(-(1/6:ℝ)))

private lemma ratio_lt : (2:ℝ)^(-(1/6:ℝ)) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

lemma cumulative_nonneg (hk : 0 ≤ K) : 0 ≤ cumulative K :=
  div_nonneg hk (sub_nonneg.mpr ratio_lt.le)

lemma cumulative_ge (hk : 0 ≤ K) : K ≤ cumulative K := by
  unfold cumulative
  apply (le_div_iff₀ (sub_pos.mpr ratio_lt)).mpr
  exact mul_le_of_le_one_right hk (sub_le_self _ (by positivity))

lemma cumulative_step (hu : 0 < u) (K : ℝ) :
    K*u^(-(1/6:ℝ)) + cumulative K*(2*u)^(-(1/6:ℝ)) =
      cumulative K*u^(-(1/6:ℝ)) := by
  have hn := (sub_pos.mpr ratio_lt).ne'
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hu.le]
  unfold cumulative
  field_simp
  ring

omit [NeZero d] in
theorem Adjacent.compare (h : Adjacent D G C L K) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hu : 4 < u) (hv : u ≤ v) (hx : 1+|x|+|t| ≤ L*u^(1/32:ℝ)) :
    Close D.ν (oscillation C G u⁻¹ x t) (oscillation C G v⁻¹ x t)
      (cumulative K*u^(-(1/6:ℝ))) := by
  obtain ⟨k,hk'⟩ := pow_unbounded_of_one_lt (v/u) (by norm_num : (1:ℝ) < 2)
  have hh := ((div_lt_iff₀ (by linarith only [hu] : 0 < u)).mp hk').le
  clear hk'
  induction k generalizing u with
  | zero =>
    have hu' : 0 < u := by linarith
    rw [pow_zero,one_mul] at hh
    have h₁ := h hu hv (by linarith) hx
    exact ⟨h₁.finite,h₁.bound.trans (mul_le_mul_of_nonneg_right (cumulative_ge hk)
      (by positivity))⟩
  | succ k ih =>
    have hu' : 0 < u := by linarith
    by_cases h₀ : v ≤ 2*u
    · have h₁ := h hu hv h₀ hx
      exact ⟨h₁.finite,h₁.bound.trans (mul_le_mul_of_nonneg_right (cumulative_ge hk)
        (by positivity))⟩
    have h₁ := h hu (by linarith : u ≤ 2*u) le_rfl hx
    have h₂ : v ≤ 2^k*(2*u) := by rwa [pow_succ,mul_assoc] at hh
    have h₃ := ih (by linarith : 4 < 2*u) (le_of_not_ge h₀)
      (hx.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu'.le (by linarith)
        (by norm_num)) hl)) h₂
    rw [← cumulative_step hu' K]
    exact h₁.trans h₃

theorem Model.compare [NeZero (d-1)] (h : Model D F q) (hf : Version D F G)
    (C : Cutoff) (hL : 1 ≤ L) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {u v x t : ℝ}, 4 < u → u ≤ v → 1+|x|+|t| ≤ L*u^(1/32:ℝ) →
      Close D.ν (oscillation C G u⁻¹ x t) (oscillation C G v⁻¹ x t)
        (c*u^(-(1/6:ℝ))) := by
  obtain ⟨K,hk,hK⟩ := h.adjacent hf C hL
  exact ⟨_,cumulative_nonneg hk.le,hK.compare hk.le (zero_le_one.trans hL)⟩

end Kpz.Headline.Static
