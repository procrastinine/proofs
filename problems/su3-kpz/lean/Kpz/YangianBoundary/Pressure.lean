import Kpz.ThermalHierarchy.Boundary

/-!
# Convex excess pressure from individual insertions

Suppose one more register can always be placed next to a clean
interval, leaving the others at bounded density on the other half
of the system. If the resulting increment converges uniformly up
to any fixed density, telescoping gives both the pressure per cell
and its affine dependence on the register count.
-/

noncomputable section

open Filter Topology Finset Kpz.ThermalHierarchy

namespace Kpz.Yangian.BoundaryRow

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def rescale (A : Cell E) (L : ℕ) : Cell E :=
  { A with weight := A.weight / L, nonneg := div_nonneg A.nonneg (by positivity) }

lemma rescale_value (A : Cell E) (L : ℕ) (x : E) :
    (rescale A L).value x = A.value x / L := by
  rw [Cell.value, rescale, Cell.value]
  dsimp
  ring

def UniformCost (L : ℕ → ℕ) (P : ℕ → ℕ → ℝ) (f : ℝ) : Prop :=
  ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j < m*L n,
    |P n (j+1) - P n j - f| ≤ ε

lemma approach {L : ℕ → ℕ} {P : ℕ → ℕ → ℝ} {p f : ℝ}
    (hl : ∀ᶠ n : ℕ in atTop, 0 < L n)
    (hp : Tendsto (fun n => P n 0 / L n) atTop (𝓝 p))
    (hc : UniformCost L P f) (m : ℕ) :
    Tendsto (fun n => P n (m*L n) / L n) atTop (𝓝 (p + m*f)) := by
  have h : Tendsto (fun n => (P n (m*L n) - P n 0) / L n) atTop (𝓝 (m*f)) := by
    refine Metric.tendsto_atTop.mpr ?_
    intro ε hε
    have hδ : 0 < ε / (m+1:ℝ) := by positivity
    apply eventually_atTop.mp
    filter_upwards [hl, hc m _ hδ] with n hn hN
    rw [Real.dist_eq]
    have e : (P n (m*L n) - P n 0) / (L n:ℝ) - m*f =
        (∑ j ∈ range (m*L n), (P n (j+1) - P n j - f)) / (L n:ℝ) := by
      rw [sum_sub_distrib, sum_range_sub, sum_const, card_range, nsmul_eq_mul,
        Nat.cast_mul, mul_right_comm _ (L n:ℝ), sub_div (_ - _ : ℝ),
        mul_div_cancel_right₀ _ (by positivity : (L n:ℝ) ≠ 0)]
    rw [e, abs_div, abs_of_pos (by positivity : 0 < (L n:ℝ)), div_lt_iff₀ (by positivity)]
    calc
      _ ≤ ∑ _j ∈ range (m*L n), ε / (m+1:ℝ) :=
        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => hN j (mem_range.mp hj))
      _ < ε * L n := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, ← mul_div_assoc,
          div_lt_iff₀ (by positivity)]
        nlinarith [mul_pos hε (show 0 < (L n:ℝ) by positivity)]
  refine (hp.add h).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  ring

def pressures (p f : E → ℝ) (m : ℕ) (x : E) := p x + m*f x

def splitting (L : ℕ → ℕ) (P : ℕ → ℕ → Cell E) (p f : E → ℝ)
    (hl : ∀ᶠ n : ℕ in atTop, 0 < L n)
    (hp : ∀ x, Tendsto (fun n => (P n 0).value x / L n) atTop (𝓝 (2 * p x)))
    (hc : ∀ x, UniformCost L (fun n j => (P n j).value x) (f x)) :
    Splitting (pressures p f) where
  cell m k n := rescale (P n ((m+k)*L n)) (L n)
  move m k n x := by rw [Nat.add_zero]
  limit m k x := by
    simp only [rescale_value, pressures]
    rw [show p x + m * f x + (p x + k * f x) = 2*p x + ((m+k : ℕ):ℝ) * f x by
      push_cast; ring]
    exact approach hl (hp x) (hc x) _

end Kpz.Yangian.BoundaryRow
