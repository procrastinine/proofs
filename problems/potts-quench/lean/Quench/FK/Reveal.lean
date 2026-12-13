module

public import Quench.FK.Merger

/-!
# Revealing one random-cluster edge

The next edge can have an arbitrary unexplored environment. Its open
probability depends on that environment through the mean connectivity
with the edge deleted. With the edge retained a different identity
relates the occupation directly to a full connectivity test.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

variable {V E : Type*} [DecidableEq E]

def occupied (e : E) (ω : Finset E) : ℝ := if e ∈ ω then 1 else 0

theorem occupied_mono (e : E) : Monotone (occupied e) := by
  intro x y h
  by_cases hx : e ∈ x
  · simp [occupied, hx, h hx]
  · simp [occupied, hx]
    split <;> simp

namespace Model

variable (P : Model V E) (r : Setoid V) (T : Finset E) (e : E)

theorem weight_insert {e : E} {ω : Finset E} (h : e ∉ ω) :
    P.weight r (insert e ω) = P.odds e * P.weight (r ⊔ wire (P.ends e)) ω := by
  rw [weight, openProd, prod_insert h, links_insert, ← sup_assoc, mul_assoc]
  rfl

theorem total_insert (h : e ∉ T) (f : Finset E → ℝ) :
    P.total r (insert e T) f = P.total r T f +
      P.odds e * P.total (r ⊔ wire (P.ends e)) T (fun ω => f (insert e ω)) := by
  unfold total
  rw [sum_powerset_insert h, mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun ω hω => ?_)
  rw [weight_insert P r (show e ∉ ω from fun he => h (mem_powerset.mp hω he)), mul_assoc]

theorem Z_insert (h : e ∉ T) :
    P.Z r (insert e T) = P.Z r T + P.odds e * P.Z (r ⊔ wire (P.ends e)) T :=
  P.total_insert r T e h (fun _ => 1)

omit [DecidableEq E] in
def chance (e : E) : ℝ :=
  P.odds e * P.factor r T (P.ends e) / (P.q + P.odds e * P.factor r T (P.ends e))

omit [DecidableEq E] in
theorem chance_mem : P.chance r T e ∈ Set.Ico (0 : ℝ) 1 := by
  have hn := mul_nonneg (P.nonneg e) (P.factor_pos r T (P.ends e)).le
  have hp := add_pos_of_pos_of_nonneg P.q_pos hn
  exact ⟨div_nonneg hn hp.le, (div_lt_one hp).mpr (lt_add_of_pos_left _ P.q_pos)⟩

omit [DecidableEq E] in
theorem chance_eq :
    P.q * P.chance r T e =
      (1 - P.chance r T e) * P.odds e * P.factor r T (P.ends e) := by
  have hp := add_pos_of_pos_of_nonneg P.q_pos
    (mul_nonneg (P.nonneg e) (P.factor_pos r T (P.ends e)).le)
  unfold chance
  field_simp
  ring

omit [DecidableEq E] in
theorem chance_bound :
    P.odds e / (P.q + P.odds e) ≤ P.chance r T e ∧
    P.chance r T e ≤ P.odds e / (1 + P.odds e) := by
  have hp := add_pos_of_pos_of_nonneg P.q_pos
    (mul_nonneg (P.nonneg e) (P.factor_pos r T (P.ends e)).le)
  unfold chance
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg P.q_pos (P.nonneg e)) hp,
    div_le_div_iff₀ hp (add_pos_of_pos_of_nonneg one_pos (P.nonneg e))]
  constructor
  · have h := mul_le_mul_of_nonneg_left (P.factor_one r T (P.ends e))
      (mul_nonneg P.q_pos.le (P.nonneg e))
    linarith
  · have h := mul_le_mul_of_nonneg_left (P.factor_le r T (P.ends e)) (P.nonneg e)
    linarith

variable [Finite V]

theorem Z_chance (h : e ∉ T) :
    P.Z r (insert e T) * P.chance r T e = P.odds e * P.Z (r ⊔ wire (P.ends e)) T := by
  have he := P.merge_partition r T (P.ends e)
  have hp := add_pos_of_pos_of_nonneg P.q_pos
    (mul_nonneg (P.nonneg e) (P.factor_pos r T (P.ends e)).le)
  rw [Z_insert _ _ _ _ h, chance, ← mul_div_assoc, div_eq_iff hp.ne']
  linear_combination -P.odds e * he

theorem mean_insert (h : e ∉ T) (f : Finset E → ℝ) :
    P.mean r (insert e T) f =
      (1 - P.chance r T e) * P.mean r T f +
      P.chance r T e * P.mean (r ⊔ wire (P.ends e)) T (fun ω => f (insert e ω)) := by
  apply mul_left_cancel₀ (P.Z_pos r (insert e T)).ne'
  rw [Z_mean, total_insert _ _ _ _ h, mul_add, ← mul_assoc, ← mul_assoc,
    mul_sub, mul_one, Z_chance _ _ _ _ h, Z_insert _ _ _ _ h,
    add_sub_cancel_right, Z_mean, mul_assoc, Z_mean]

theorem edge_marginal (h : e ∉ T) :
    P.mean r (insert e T) (occupied e) = P.chance r T e := by
  have hz : P.mean r T (occupied e) = 0 := by
    rw [← P.mean_const r T 0]
    refine P.mean_congr r T fun ω hω => ?_
    simp [occupied, show e ∉ ω from fun he => h (hω he)]
  rw [mean_insert _ _ _ _ h, hz]
  simp [occupied, mean_const]

theorem retained_connection (h : e ∉ T) :
    P.prob r (insert e T) (P.ends e) =
      (1 - P.chance r T e) * P.prob r T (P.ends e) + P.chance r T e := by
  have hc (ω : Finset E) : P.connect r (P.ends e) (insert e ω) = 1 := by
    unfold connect
    rw [links_insert]
    have hle : wire (P.ends e) ≤ r ⊔ (wire (P.ends e) ⊔ links P.ends ω) :=
      le_sup_left.trans le_sup_right
    simp [linked, wire_le.mp hle]
  unfold prob
  rw [mean_insert _ _ _ _ h]
  simp only [hc, mean_const, mul_one]

/-- Exact affine comparison used for the square lattice. -/
theorem occupation (h : e ∉ T) :
    P.mean r (insert e T) (occupied e) =
      P.odds e / (1 + P.odds e) *
      (1 / P.q + (P.q - 1) / P.q * P.prob r (insert e T) (P.ends e)) := by
  have hp := add_pos_of_pos_of_nonneg one_pos (P.nonneg e)
  have hq := P.q_pos
  have he := P.chance_eq r T e
  unfold factor at he
  rw [edge_marginal _ _ _ _ h, retained_connection _ _ _ _ h]
  field_simp
  linarith

end Model

end Quench.FK
