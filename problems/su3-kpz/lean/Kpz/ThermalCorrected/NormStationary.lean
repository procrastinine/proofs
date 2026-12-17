import Kpz.ThermalCorrected.StationaryResponse

/-!
# Absolute stationarity bound for the spin Gram matrix
-/

noncomputable section

open Finset Filter MeasureTheory
open scoped Topology

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {I J : Type} {n : ℕ} {ρ σ : ℝ}

open Kpz.Setting

variable {p : I → ℂ} {l : I → ℤ} {A B C D k : ℝ}

variable {q : J → ℂ} {m : J → ℕ} {s c : ℝ}

lemma Delayed.finite_bound (h : Delayed p l A B) (k : ℝ) (N : ℕ) :
    ‖finite p l k N‖ ≤ A := by
  refine (norm_tsum_le_tsum_norm (h.finite_absolute k N)).trans
    (((h.finite_absolute k N).tsum_le_tsum ?_ h.abs).trans h.mass)
  exact Delayed.finite_term k N

theorem gram_bound
    (hp : Delayed p l (A*s^2) B)
    (hq : Delayed q (fun j => (m j:ℤ)) (1-c/s^2) D)
    (hs : 1 ≤ s) (hc : 0 < c) (k : ℝ) (N : ℕ) :
    ‖stationary p l q m k N‖ ≤ A/c*s^4 := by
  refine ((hp.product (hq.aggregate hs hc).1).finite_bound k N).trans_eq ?_
  ring

end Kpz.ThermalTransport.FiniteRow.Renewal
