module

public import Monitored.Nets

/-!
# From annuli to a summable weight

One loss per point changes the prefactor, while the exponent is
unchanged. A new point increases the packing count at every scale
below its distance to the old set, up to the macroscopic cutoff.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

structure Scales where
  B : ℕ
  base : 4 ≤ B
  μ : ℝ
  exponent : 1 < μ

namespace Scales

variable (a : Scales)

def β := (a.B : ℝ)^a.μ

theorem base_pos : 0 < a.B := by have := a.base; omega
theorem base_large : 1 < a.B := by have := a.base; omega

theorem one_le : 1 ≤ a.β :=
  Real.one_le_rpow (by exact_mod_cast a.base_large.le) (zero_le_one.trans a.exponent.le)

theorem positive : 0 < a.β := zero_lt_one.trans_le a.one_le

def decay := Decay.power (a.β^2) a.μ (sq_nonneg _) a.exponent

theorem round (m : ℕ) :
    a.β / a.β^(Nat.log a.B m) ≤ a.decay.q m := by
  let j := Nat.log a.B m
  have h : (m:ℝ)+1 ≤ (a.B:ℝ)^(j+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self a.base_large m
  have h' : ((m:ℝ)+1)^a.μ ≤ a.β^(j+1) := by
    apply le_trans (Real.rpow_le_rpow (by positivity) h (zero_le_one.trans a.exponent.le))
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity)]
    exact le_rfl
  have hb := a.positive
  change a.β / a.β^j ≤ a.β^2 / ((m:ℝ)+1)^a.μ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [pow_succ] at h'
  exact (mul_le_mul_of_nonneg_left h' hb.le).trans_eq (by ring)

end Scales

namespace Distance

variable {E : Type*} (d : Distance E) (a : Scales) (N : ℕ) (S : Finset E)

def nearest (x : E) :=
  (insert N (S.image (d.δ x))).min' (insert_nonempty _ _)

theorem attained (x : E) :
    d.nearest N S x = N ∨ ∃ y ∈ S, d.δ x y = d.nearest N S x :=
  (mem_insert.mp (min'_mem _ _)).imp_right mem_image.mp

theorem nearest_cap (x : E) : d.nearest N S x ≤ N :=
  min'_le _ _ (mem_insert_self _ _)

theorem nearest_le (x : E) {y : E} (hy : y ∈ S) :
    d.nearest N S x ≤ d.δ x y :=
  min'_le _ _ (mem_insert_of_mem (mem_image_of_mem (d.δ x) hy))

def weight := a.β^S.card / a.β^(d.potential S a.B (Nat.log a.B N))

theorem weight_pos : 0 < d.weight a N S := by
  have := a.positive
  unfold weight
  positivity

theorem weight_empty : d.weight a N ∅ = 1 := by
  have he (r : ℕ) : d.net ∅ r = ∅ := Subset.antisymm (d.subset _ _) (empty_subset _)
  simp [weight, potential, he]

variable [DecidableEq E]

theorem tests_weight :
    (1 / a.β)^(d.tests S a.B (Nat.log a.B N)).card ≤ d.weight a N S := by
  have h := d.enough S a.base (Nat.log a.B N)
  have h' : d.potential S a.B (Nat.log a.B N) ≤
      (d.tests S a.B (Nat.log a.B N)).card + S.card := by omega
  have hb := a.positive
  rw [weight, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm,
    ← pow_add]
  exact pow_le_pow_right₀ a.one_le h'

theorem weight_insert {x : E} (hx : x ∉ S) :
    d.weight a N (insert x S) ≤ d.weight a N S * a.decay.q (d.nearest N S x) := by
  let m := d.nearest N S x
  have hm (y : E) (hy : y ∈ S) : a.B^Nat.log a.B m ≤ d.δ x y ∨ Nat.log a.B m = 0 := by
    by_cases h : m = 0
    · simp [h]
    · exact .inl ((Nat.pow_log_le_self a.B h).trans (d.nearest_le N S x hy))
  have h := d.potential_grows x a.B (Nat.log a.B N) (Nat.log a.B m)
    (Nat.log_monotone (d.nearest_cap N S x)) hx hm a.base_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left (a.round m) (d.weight_pos a N S).le)
  rw [weight, weight, card_insert_of_notMem hx, pow_succ, div_mul_div_comm, ← pow_add]
  have := a.positive
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ a.one_le h)

end Distance

end Monitored.Row
