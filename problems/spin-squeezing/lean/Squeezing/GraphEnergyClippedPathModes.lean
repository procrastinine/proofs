module

public import Squeezing.GraphEnergyClippedPathSpectrum

@[expose] public section

/-!
# Positive Neumann modes and their cumulative sums

Prefix sums of the unnormalized site modes are the normalized edge
modes. This identity proves positivity without a separate graph
connectivity hypothesis.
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

theorem integrate (k : Fin r) (w : Fin (r+1) → ℝ) :
    ∑ i, s.a k i * w i = ∑ e, s.b k e * (w e.castSucc - w e.succ) := by
  simp only [s.lift,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [←mul_sum,gradient_apply]

theorem orthogonal (k l : Fin r) :
    ∑ i, s.a k i*s.a l i = if k=l then s.rate k else 0 := by
  rw [s.integrate]
  simp only [s.grad,← mul_assoc,←sum_mul,s.basis]
  split <;> simp_all

theorem prefix_sum (k e : Fin r) : ∑ i, s.a k i * step e i = s.b k e := by
  rw [s.integrate]
  simp [step_diff]

theorem pos (k : Fin r) : 0 < s.rate k := by
  have hh : (∑ i, (s.a k i)^2) = s.rate k := by
    simpa only [sq,ite_true] using s.orthogonal k k
  have he := s.basis k k
  rw [ite_eq_left rfl] at he
  by_contra! hu
  have hn : ∀ i, s.a k i = 0 := by
    intro i
    have hi : (s.a k i)^2 ≤ ∑ j, (s.a k j)^2 := single_le_sum
      (f := fun j => (s.a k j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    nlinarith
  have hb : ∀ e, s.b k e = 0 := by
    intro e
    rw [←s.prefix_sum]
    simp [hn]
  simp [hb] at he

end Spectrum

end Path

end Squeezing.GraphEnergy.Clipped
