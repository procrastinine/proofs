module

public import Quench.Potts.Columns.BlockControl

/-!
# Extending a real partition test to every multiple
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Slab

open Matrix Heat
open scoped Classical

universe u
variable {C Y : Type u} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  {β d : ℝ} {n l p : ℕ} {a : C → ℝ}

local notation "Ω" n:arg => (Fin n → C)
local notation "Op" n:arg => (Matrix (Fin n → C) (Fin n → C) ℂ)


variable [Nonempty C] {k : ℕ} {r : ℝ}

theorem Z_multiple (hβ : 0 < β) (hn : 0 < n) (hk : 0 < k) (a : C → ℝ) :
    Z β a (k*n) ≤ Z β a n ^ k := by
  refine le_of_tendsto_of_tendsto (bare_limit β a _) ((bare_limit β a n).pow k) ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  obtain ⟨Y,hY,U,hU⟩ := interface_gram (C := C) p hβ (by positivity : 0 < (p:ℝ)⁻¹)
  rw [bare_eq hU.symm (Nat.mul_pos hk hn) hp,bare_eq hU.symm hn hp]
  exact (gram U a hβ.le (by positivity)).trace_multiple hk n

theorem RealTest.power (ht : RealTest β a n r) (hβ : 0 < β)
    (hn : 0 < n) (hk : 0 < k) (hr : 0 ≤ r) :
    Z β a n ^ k ≤ (1+r)^k * Z β a (k*n) := by
  refine le_of_tendsto_of_tendsto ((bare_limit β a n).pow k)
    ((bare_limit β a _).const_mul _) ?_
  have h₁ := (bare_limit β a n).eventually (lt_mem_nhds (Z_pos β a n))
  have h₂ := ((bare_limit β a n).pow 2).eventually_lt
    ((bare_limit β a (2*n)).const_mul (1+r)) ht
  filter_upwards [h₁,h₂,eventually_gt_atTop 0] with p hz he hp
  obtain ⟨Y,hY,U,hU⟩ := interface_gram (C := C) p hβ (by positivity : 0 < (p:ℝ)⁻¹)
  symm at hU
  rw [bare_eq hU hn hp] at hz
  have : Nonempty Y := by
    by_contra h
    have : IsEmpty Y := not_nonempty_iff.mp h
    simp [trace] at hz
  obtain ⟨P⟩ := Peak.exists_of_power (gram U a hβ.le (by positivity : 0 ≤ (p:ℝ)⁻¹)) hn hz
  rw [bare_eq hU hn hp,bare_eq hU (by omega) hp] at he
  rw [bare_eq hU hn hp,bare_eq hU (Nat.mul_pos hk hn) hp,
    P.original n,P.original (k*n),P.partition n,mul_pow,← pow_mul,Nat.mul_comm n,
    mul_left_comm ((1+r)^k)]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀
    (add_nonneg zero_le_one (P.excess_nonneg n))
    (add_le_add_right (P.criterion hr he.le) _) k).trans
    (le_mul_of_one_le_right (by positivity) (P.trace_lower _))) (pow_nonneg P.high_pos.le _)

theorem RealTest.compare (ht : RealTest β a n r) (hβ : 0 < β)
    (hn : 0 < n) (hk : 0 < k) (hr : 0 ≤ r) {b : C → ℝ} {K : ℝ}
    (hx : (1+r) * Z β b n ≤ K * Z β a n) :
    Z β b (k*n) ≤ K^k * Z β a (k*n) := by
  have ha := Z_pos β a n
  have hb := Z_pos β b n
  have hp : 0 < K := pos_of_mul_pos_left ((by positivity : 0 < (1+r)*Z β b n).trans_le hx) ha.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+r)^k)
  rw [mul_left_comm _ (K^k)]
  refine (mul_le_mul_of_nonneg_left (Z_multiple hβ hn hk b) (by positivity)).trans ?_
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) hx k).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (ht.power hβ hn hk hr) (by positivity)

end Quench.Potts.Spatial.Slab
end
