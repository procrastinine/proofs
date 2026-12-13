module

public import Mbl.Intervals.Weights

/-!
# Simultaneous success on all intervals

The events are grouped by first nominal position and cell length.
Their supports may overlap arbitrarily. Exterior conditional failure
bounds imply a lower bound on success in every subinterval and an
upper bound for any additional local exception after conditioning
on the simultaneous success event.
-/

@[expose] public section

noncomputable section

namespace Mbl.Intervals

open MeasureTheory Finset Mbl.Probability.Front
open scoped Topology

namespace Geometry

variable {I : Type*} {S : I → Set ℤ} {y : I → ℤ} {w : I → ℕ} {R : ℕ}
variable {T B : ℝ} (h : Geometry S y w R)

include h in
/-- The geometric cost bound applies to any test with support in
the indicated neighborhood, whether or not it is one of the failures. -/
theorem local_cost (hB : 1 ≤ B) (hR : 8 * (2*(R : ℝ)+1) ≤ Real.exp (10*T))
    {W : Set ℤ} {z : ℤ} {m : ℕ} (hw : Within W z R m)
    (t : Finset I) (ht : ∀ j ∈ t, ¬ Disjoint W (S j)) :
    ∑ j ∈ t, cost T B (w j) ≤ ((m : ℝ)+1)/4 := by
  have hh := total_cost w t T hB h.positive ((2*R+1)*(m+1))
    (fun _ hk => h.neighbors_product hw t ht hk)
  refine hh.trans ?_
  push_cast
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith [mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ (m : ℝ)+1)]

include h in
theorem global_cost (hT : 1 ≤ T) (hB : 1 ≤ B)
    (t : Finset I) {n : ℕ} (hn : (t.image y).card ≤ n) :
    ∑ j ∈ t, cost T B (w j) ≤ Real.exp (-T)^2 * n := by
  have hh := total_cost w t T hB h.positive n (fun k hk =>
    (h.positions t k).trans (hn.trans (Nat.le_mul_of_pos_right n hk)))
  refine hh.trans ?_
  have hd : 2 ≤ Real.exp (8*T) := by linarith [Real.add_one_le_exp (8*T)]
  have he : 2 * Real.exp (-10*T) ≤ Real.exp (-T)^2 := by
    refine (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le).trans_eq ?_
    rw [sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {σ : ℤ → MeasurableSpace Ω} {E : I → Set Ω}
    {J : Set ℤ} {V : Set Ω}
    (hT : 1 ≤ T) (hB : 1 ≤ B) (hR : 8 * (2*(R : ℝ)+1) ≤ Real.exp (10*T))
    (hm : ∀ i, MeasurableSet[localSpace σ (S i)] (E i))
    (he : ∀ i, LocalUpper σ P (S i) (E i) (cap T B (w i)))

include h hT hB hR hm he in
omit [IsFiniteMeasure P] in
theorem criteria :
    Criteria σ P S E (fun i => cap T B (w i))
      (fun i => weight T B (w i)) (fun i => cost T B (w i)) := by
  refine ⟨hm,he,fun _ => (Real.exp_pos _).le,fun _ => weight_retained hT hB _,?_⟩
  intro i N _ hN
  have hc := h.local_cost hB hR (h.near i) N hN
  unfold cap weight
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) (w i))]

variable (hσ : ∀ x, σ x ≤ mΩ) (hs : ∀ i, S i ⊆ J)

include h hT hB hR hm he hσ hs in
/-- Given any exterior event, successful avoidance of all grouped
failures has conditional probability at least exp(−λ² n) for λ = exp(−T). -/
theorem success (t : Finset I) {n : ℕ} (hn : (t.image y).card ≤ n) :
    LocalLower σ P J (avoid E t) (Real.exp (-(Real.exp (-T)^2 * n))) := by
  refine ((h.criteria hT hB hR hm he).success hσ hs t).mono ?_
  exact Real.exp_le_exp.mpr (neg_le_neg (h.global_cost hT hB t hn))

include h hT hB hR hm he hσ hs in
/-- Conditioning on all successful tests increases the probability of
an additional local event by at most a factor of two. This comparison
continues to hold in the presence of extra exterior observations. -/
theorem additional {W : Set ℤ} {F : Set Ω} {z : ℤ} {q : ℝ}
    (hw : W ⊆ J) (hlocal : Within W z R 1)
    (hf : LocalUpper σ P W F q) (hq : 0 ≤ q) (t : Finset I)
    (hv : MeasurableSet[localSpace σ Jᶜ] V) :
    P.real (F ∩ (avoid E t ∩ V)) ≤ 2 * q * P.real (avoid E t ∩ V) := by
  have hh (N : Finset I) (_ : N ⊆ t) (ht : ∀ j ∈ N, ¬ Disjoint W (S j)) :
      ∑ j ∈ N, cost T B (w j) ≤ 1/2 := by
    exact (h.local_cost hB hR hlocal N ht).trans_eq (by norm_num)
  have hu := (h.criteria hT hB hR hm he).additional hσ hs hw hf hq t hh hv
  have hhalf : Real.exp (1/2) ≤ 2 := by
    have hh' := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hh'
    norm_num at hh'
    exact hh'
  exact hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hhalf hq) measureReal_nonneg)

end Geometry

end Mbl.Intervals
