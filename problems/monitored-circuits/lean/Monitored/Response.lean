module

public import Monitored.Replacement
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A band of long bonds and the one-arm exponent

The first result is for arbitrary finite independent bond laws.
It allows a redistribution of probabilities on the original graph.
For a square, the scale variable is the band intensity times the
square of a one-arm probability. The one-arm estimates are explicit
hypotheses throughout.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology

namespace Monitored

namespace Wiring

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Wiring V E} {P : Bonds E} (Q : Bonds E)
    {J : E → Prop} (T : E → Prop) (A B : Set V)

/-- Two-sided crossing response after varying the probabilities.
P is the original graph augmented by the band J. Q is the actual
bond law after adjusting costs. T restricts the lower-bound test. -/
theorem response {x r s c C K : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (hC : 0 < C)
    (hK : 1 ≤ K) (hr : 0 ≤ r) (hp : 0 ≤ s) (hz : r * s ≤ K * x)
    (h : G.MassBound P J r) (hs : G.Susceptibility P J s)
    (ha : energy (G.arm P J A) ≤ s) (hb : energy (G.arm P J B) ≤ s)
    (h₁ : c * x ≤ P.avg (G.bridgeMass J T A B P))
    (h₂ : P.avg (G.bridgeMass J T A B P) ≤ C * x)
    (h₃ : P.avg (fun z => G.bridgeMass J T A B P z ^ 2) ≤ C * x ^ 2)
    (hd : 4 * ∑ e, P.change Q e ≤ (c ^ 2 / (4*C) * min 1 x)^2) :
    c ^ 2 / (4*C) * min 1 x ≤ G.crossing Q A B - G.original P J A B ∧
    G.crossing Q A B - G.original P J A B ≤ (5/2 * K + c ^ 2 / (4*C)) * min 1 x := by
  have hl := G.gain_lower J T A B P hx hc hC h₁ h₂ h₃
  have hu := gain_upper h hs hr hp A B ha hb
  have hkm : min 1 (r*s) ≤ K * min 1 x := by
    rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ K), mul_one]
    exact min_le_min hK hz
  have he : (G.crossing P A B - G.crossing Q A B)^2 ≤ (c ^ 2 / (4*C) * min 1 x)^2 :=
    (P.replacement Q _).trans hd
  have hd' := (sq_le_sq.mp he).trans_eq (abs_of_nonneg (by positivity))
  have hl' : c^2 / (2*C) = 2 * (c^2 / (4*C)) := by ring
  rw [hl', gain] at hl
  rw [gain] at hu
  constructor
  · linarith [(abs_le.mp hd').2]
  · linarith [(abs_le.mp hd').1]

end Wiring

/-- Scale for possible long bonds on equal-time rows of a square. -/
def band (a n α π₁ : ℝ) := a * n ^ (3 - α) * π₁^2

theorem band_power {n : ℝ} (hn : 0 < n) (a α b ξ : ℝ) :
    band a n α (b * n^(-ξ)) = a * b^2 * n ^ (3 - 2*ξ - α) := by
  unfold band
  rw [mul_pow, sq (n ^ (-ξ)), ← Real.rpow_add hn,
    show 3 - 2*ξ - α = (3 - α) + (-ξ + -ξ) by ring, Real.rpow_add hn (3 - α)]
  ring

theorem band_sandwich {n a b B ξ π₁ : ℝ} (hn : 0 < n) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hl : b * n ^ (-ξ) ≤ π₁) (hu : π₁ ≤ B * n ^ (-ξ)) (α : ℝ) :
    a * b^2 * n ^ (3 - 2*ξ - α) ≤ band a n α π₁ ∧
    band a n α π₁ ≤ a * B^2 * n ^ (3 - 2*ξ - α) := by
  rw [← band_power hn, ← band_power hn]
  have hb' : 0 ≤ b * n ^ (-ξ) := by positivity
  unfold band
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb' hl _) (by positivity),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb'.trans hl) hu _) (by positivity)⟩

theorem square_exponent : (3:ℝ) - 2 * (5/48) = 67/24 := by norm_num

theorem square_persistent {n a b π₁ α c Δ : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hα : α ≤ 67/24) (hπ : b * n ^ (-(5/48:ℝ)) ≤ π₁)
    (hl : c * min 1 (band a n α π₁) ≤ Δ) :
    0 < c * min 1 (a * b^2) ∧ c * min 1 (a * b^2) ≤ Δ := by
  have h : 1 ≤ n ^ (3 - 2*(5/48:ℝ) - α) := Real.one_le_rpow hn (by linarith)
  have h₁ : 0 < n := by linarith
  have h₂ : a * b^2 ≤ band a n α π₁ := by
    calc
      _ ≤ a * b^2 * n ^ (3 - 2*(5/48:ℝ) - α) := le_mul_of_one_le_right (by positivity) h
      _ = band a n α (b * n ^ (-(5/48:ℝ))) := (band_power h₁ _ _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hπ 2) (by positivity)
  exact ⟨by positivity, (mul_le_mul_of_nonneg_left (min_le_min le_rfl h₂) hc.le).trans hl⟩

theorem square_vanishing {a B α C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hα : 67/24 < α) {π₁ Δ : ℕ → ℝ}
    (hπ : ∀ᶠ n in atTop, 0 ≤ π₁ n ∧ π₁ n ≤ B * (n:ℝ) ^ (-(5/48:ℝ)))
    (hΔ : ∀ᶠ n in atTop, 0 ≤ Δ n ∧ Δ n ≤ C * min 1 (band a n α (π₁ n))) :
    Tendsto Δ atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' : Tendsto (fun n : ℕ => C * (a * B^2 * (n:ℝ) ^ (3 - 2*(5/48:ℝ) - α)))
      atTop (𝓝 0) := by
    rw [square_exponent, ← neg_sub]
    simpa [Function.comp_def] using (h.const_mul (a * B^2)).const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (hΔ.mono fun _ h => h.1)
  filter_upwards [hπ, hΔ, eventually_gt_atTop 0] with n hn hd hn'
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn'
  refine hd.2.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) hC)
  rw [← band_power hpos]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.1 hn.2 2) (by positivity)

end Monitored
