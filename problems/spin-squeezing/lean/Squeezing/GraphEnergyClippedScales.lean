module

public import Squeezing.GraphEnergyClippedBessel
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-!
# Bounding the inverse trace by increasing spatial scales

When the sizes of boxes grow faster than the inverse frequency cutoffs,
the sum of their contributions is uniformly bounded per spin. A finite
version also controls a regularized trace in recurrent dimensions.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
namespace Walk
variable (p : Walk Γ)


variable {C r b : ℝ}

def Detects (S : Finset Γ) (t : ℝ) :=
  ∀ k : Mode Γ, t*p.rate k < 1 → 1/2 ≤ window S k

structure Scales (p : Walk Γ) (C r b : ℝ) : Prop where
  start : 0 < C
  ratio : 0 < r
  base : 0 < b
  cover : ∀ n : ℕ, ∃ S : Finset Γ, (S = univ ∨ b^n ≤ S.card) ∧ p.Detects S (C*r^n)
  endpt : ∃ n : ℕ, p.Detects univ (C*r^n)

theorem truncate_trace (μ t : ℝ) : p.truncated μ t ≤ p.trace μ :=
  sum_le_sum fun _ _ => min_le_right _ _

theorem trace_at (hμ : 0 < μ) {t : ℝ} (ht : μ⁻¹ ≤ t) : p.truncated μ t = p.trace μ := by
  refine sum_congr rfl fun k _ => min_eq_right (le_trans ?_ ht)
  rw [inverse]
  split
  · positivity
  exact inv_anti₀ hμ (le_add_of_nonneg_left (p.rate_nonneg k))

theorem geometric (h : p.Scales C r b) (hμ : 0 ≤ μ) (n : ℕ) :
    p.truncated μ (C*r^n) ≤ C*volume Γ *
      (1+4*r*∑ i ∈ range n, (r/b)^i) := by
  have hc := h.start
  have hr := h.ratio
  have hb := h.base
  have hv := vol_pos Γ
  induction n with
  | zero => simpa [mul_comm] using p.truncated_le μ C
  | succ n ih =>
    have ht : p.truncated μ (C*r^(n+1)) ≤ p.truncated μ (C*r^n) +
        4*(C*r^(n+1))*(volume Γ/b^n) := by
      obtain ⟨S,hu,hw⟩ := h.cover n
      rcases hu with rfl|hu
      · rw [p.truncated_univ hμ (by positivity) hw]
        exact (p.truncate_trace _ _).trans (le_add_of_nonneg_right (by positivity))
      refine (p.truncated_step hμ S (by positivity) (by positivity : 0 ≤ C*r^(n+1)) hw).trans ?_
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hv.le (by positivity) hu) (by positivity))
    refine ht.trans ((add_le_add ih le_rfl).trans_eq ?_)
    rw [sum_range_succ,div_pow,pow_succ]
    ring

theorem trace_finite (h : p.Scales C r b) (hμ : 0 < μ) (n : ℕ)
    (hn : μ⁻¹ ≤ C*r^n) :
    p.trace μ ≤ C*volume Γ * (1+4*r*∑ i ∈ range n, (r/b)^i) :=
  (p.trace_at hμ hn).symm.trans_le (p.geometric h hμ.le n)

def traceCost (C r b : ℝ) := C*(1+4*r*(1-r/b)⁻¹)

theorem trace_uniform (h : p.Scales C r b) (hμ : 0 ≤ μ) (hrb : r < b) :
    p.trace μ ≤ traceCost C r b * volume Γ := by
  have hc := h.start
  have hr := h.ratio
  have hb := h.base
  have hv := vol_pos Γ
  obtain ⟨n,hn⟩ := h.endpt
  have hq : 0 < 1-r/b := sub_pos.mpr ((div_lt_one hb).mpr hrb)
  have hu : ∑ i ∈ range n, (r/b)^i ≤ (1-r/b)⁻¹ := by
    rw [←one_div,le_div_iff₀ hq]
    have hg := geom_sum_mul (r/b) n
    linarith only [hg,show 0 ≤ (r/b)^n by positivity]
  rw [←p.truncated_univ hμ (by positivity) hn]
  refine (p.geometric h hμ n).trans ?_
  rw [traceCost,mul_right_comm C _ (volume Γ)]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hu (by positivity))) (by positivity)

end Walk


end Squeezing.GraphEnergy.Clipped
