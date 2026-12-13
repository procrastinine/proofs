module

public import Squeezing.GraphEnergyClippedPathProbe

@[expose] public section

/-!
# Clipping the path modes

The squared spin difference at an edge is at most one. Each normalized
edge mode consequently contributes at most one half to the correction.
Modes of larger intensity can be omitted in a one-sided estimate.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open scoped ComplexConjugate InnerProductSpace

namespace Path
variable {N r : ℕ} {v : Space N} {i j : Fin N} {y z : ℝ}


namespace Spectrum
variable (s : Spectrum r)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def intensity (w : Fin (r+1) → H) (k : Fin r) := ‖project s.a w k‖^2/s.rate k

def clip (w : Fin (r+1) → H) := univ.filter fun k => s.intensity w k ≤ 1/2

def edgeMean (d : Fin r → ℝ) (k : Fin r) := ∑ e, s.b k e^2*d e

theorem edge_sum (d : Fin r → ℝ) (L : Finset (Fin r)) :
    ∑ k ∈ L, s.edgeMean d k = ∑ e, s.gain L e * d e := by
  simp only [edgeMean,gain,sum_mul]
  rw [sum_comm]

theorem edge_total (d : Fin r → ℝ) : ∑ k, s.edgeMean d k = ∑ e, d e := by
  rw [s.edge_sum]
  simp only [gain,s.basis',one_mul]

theorem edge_bound {d : Fin r → ℝ} (h : ∀ e, d e ≤ 1/2) (k : Fin r) :
    s.edgeMean d k ≤ 1/2 := by
  calc
    _ ≤ ∑ e, s.b k e^2 * (1/2) := sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (h _) (sq_nonneg _)
    _ = _ := by rw [←sum_mul]; simp only [sq,s.basis,ite_true,one_mul]

theorem clipped_cost (w : Fin (r+1) → H) :
    ∑ e, ‖s.signal (s.clip w) w e‖^2 ≤ (r:ℝ)*(r+1)/2 := by
  rw [s.signal_cost]
  calc
    _ ≤ ∑ k ∈ s.clip w, (s.rate k)⁻¹ * (1/2) := sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (show s.intensity w k ≤ 1/2 from (mem_filter.mp hk).2)
        (inv_nonneg.mpr (s.pos _).le)
    _ ≤ ∑ k, (s.rate k)⁻¹ * (1/2) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun k _ _ => mul_nonneg (inv_nonneg.mpr (s.pos _).le) (by norm_num))
    _ ≤ _ := by rw [←sum_mul]; linarith only [s.trace_bound]

theorem clipped_error (w : Fin (r+1) → H) {d : Fin r → ℝ} (h : ∀ e, d e ≤ 1/2) :
    (∑ e, d e) - ∑ i, ‖w i‖^2 ≤
    ∑ e, (s.gain (s.clip w) e * d e - ⟪w e.castSucc-w e.succ,s.signal (s.clip w) w e⟫_ℝ) := by
  rw [sum_sub_distrib,s.response,←s.edge_sum,←s.edge_total]
  refine (sub_le_sub_left (bessel s.orthogonal s.pos w) _).trans ?_
  rw [←sum_sub_distrib,←sum_sub_distrib,clip,sum_filter]
  apply sum_le_sum
  intro k _
  split
  · exact le_rfl
  next h' =>
    exact sub_nonpos.mpr ((s.edge_bound h _).trans (le_of_not_ge h'))

end Spectrum

end Path

end Squeezing.GraphEnergy.Clipped
