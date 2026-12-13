module

public import Squeezing.GraphEnergyClippedPathTrace

@[expose] public section

/-!
# Selecting a subset of the modes

For any subset, each edge test has discrete gradient between zero and
one at that edge. The squared vector cost is diagonal in mode space.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open scoped ComplexConjugate InnerProductSpace

namespace Path
variable {N r : ℕ} {v : Space N} {i j : Fin N} {y z : ℝ}


namespace Spectrum
variable (s : Spectrum r) (L : Finset (Fin r))
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def test (e : Fin r) (i : Fin (r+1)) :=
  ∑ k ∈ L, s.b k e * (s.rate k)⁻¹ * s.a k i

def signal (w : Fin (r+1) → H) (e : Fin r) :=
  ∑ i, s.test L e i • w i

def gain (e : Fin r) := ∑ k ∈ L, s.b k e^2

theorem test_diff (e : Fin r) :
    s.test L e e.castSucc - s.test L e e.succ = s.gain L e := by
  rw [test,test,gain,←sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [←mul_sub,s.grad]
  field_simp [(s.pos k).ne']

theorem gain_nn (e : Fin r) : 0 ≤ s.gain L e := sum_nonneg fun _ _ => sq_nonneg _

theorem gain_le (e : Fin r) : s.gain L e ≤ 1 := by
  rw [←s.basis' e]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun _ _ _ => sq_nonneg _)

theorem signal_eq (w : Fin (r+1) → H) (e : Fin r) :
    s.signal L w e = ∑ k ∈ L, s.b k e • ((s.rate k)⁻¹ • project s.a w k) := by
  simp only [signal,test,sum_smul,mul_smul]
  rw [sum_comm]
  simp only [project,smul_sum]

theorem signal_cost (w : Fin (r+1) → H) :
    ∑ e, ‖s.signal L w e‖^2 = ∑ k ∈ L, (s.rate k)⁻¹ * (‖project s.a w k‖^2/s.rate k) := by
  let c := fun k => if k ∈ L then (s.rate k)⁻¹ • project s.a w k else 0
  have hc (e : Fin r) : s.signal L w e = ∑ k, s.b k e • c k := by
    rw [s.signal_eq]
    simp [c,smul_ite]
  simp only [hc,s.combine]
  rw [←sum_filter_of_ne (s := univ) (p := fun k => k ∈ L)]
  · simp only [filter_mem_eq_inter,univ_inter]
    apply sum_congr rfl
    intro k hk
    simp only [c,ite_eq_left hk,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_eq_mul_inv]
    ring
  intro k _ hk
  by_contra h
  exact hk (by simp [c,h])

theorem response (w : Fin (r+1) → H) :
    ∑ e, ⟪w e.castSucc-w e.succ,s.signal L w e⟫_ℝ =
      ∑ k ∈ L, ‖project s.a w k‖^2/s.rate k := by
  simp only [s.signal_eq,inner_sum,real_inner_smul_right]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  conv => rhs; rw [←real_inner_self_eq_norm_sq]
  rw [s.expansion]
  simp only [sum_inner,real_inner_smul_left,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun e _ => by ring

end Spectrum

end Path

end Squeezing.GraphEnergy.Clipped
