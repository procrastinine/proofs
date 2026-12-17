import Kpz.ThermalCorrected.GroupedCell

/-!
# Exponential moments of cells with polynomial weights

The same estimate applies after summing a countable family of cells
or of marked lists, since no enumeration of the objects is used.
-/

noncomputable section
open Finset Filter Topology Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {m n : ℕ} {q r : ℝ}

theorem power_moment {I : Type} {p : I → ℝ} {l : I → ℕ}
    (hp : ∀ i, 0 ≤ p i) (h : Summable (fun i => p i * q^(l i)))
    (hr : 0 < r) (hrq : r < q) (k : ℕ) :
    Summable (fun i => p i * r^(l i) * (l i:ℝ)^k) := by
  have hq := hr.trans hrq
  have ht := summable_pow_mul_geometric_of_norm_lt_one k (r:=r/q)
    (by rw [Real.norm_of_nonneg (by positivity)];exact (div_lt_one hq).mpr hrq)
  let B := ∑' n : ℕ, (n:ℝ)^k * (r/q)^n
  have hb (i : I) : (l i:ℝ)^k * (r/q)^(l i) ≤ B :=
    ht.le_tsum (l i) (fun n _ => by positivity)
  refine (h.mul_right B).of_nonneg_of_le
    (fun i => by have := hp i; positivity) fun i => ?_
  calc
    _ = p i*q^(l i) * ((l i:ℝ)^k * (r/q)^(l i)) := by
      rw [div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb i) (mul_nonneg (hp i) (by positivity))

namespace Cell
variable (L : Law)

theorem moment (m k : ℕ) :
    Summable (fun w : Cell m => prob L w * (size w:ℝ)^k) := by
  obtain ⟨x,hx,ht⟩ := exponential L m
  simpa using power_moment (fun w => (positive L w).le) ht zero_lt_one hx k

theorem tilt (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, Summable
      (fun w : Cell m => prob L w * Real.exp (c*size w) * (size w:ℝ)^k) := by
  obtain ⟨x,hx,ht⟩ := exponential L m
  obtain ⟨y,hy,hxy⟩ := exists_between hx
  have hz := zero_lt_one.trans hy
  refine ⟨Real.log y,Real.log_pos hy,fun k => ?_⟩
  simp_rw [mul_comm (Real.log y),Real.exp_nat_mul,Real.exp_log hz]
  exact power_moment (fun w => (positive L w).le) ht hz hxy k

end Cell

end Kpz.ThermalTransport.FiniteRow.Renewal

