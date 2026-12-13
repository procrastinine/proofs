module

public import Mbl.Grain.Vacuum
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Transfer of leakage bounds along an arm

A commutator estimate couples neighboring leakage norms in both
directions. Boundedness on a ray removes the growing solution.
-/

@[expose] public section

noncomputable section

namespace Mbl.Grain

variable {e : ℕ → ℝ} {q L : ℝ}

/-- A bound on the entire tail without a condition at a distant end. -/
theorem transfer (he : ∀ j, 0 ≤ e j) (hb : ∀ j, e j ≤ L)
    (hq : 0 ≤ q) (hs : q ≤ 1 / 4)
    (ht : ∀ j, e (j+1) ≤ q * (e j + e (j+1) + e (j+2))) (n : ℕ) :
    e (n+1) ≤ 2*q * e n := by
  let T := ⨆ j : ℕ, e (n+1+j)
  have bd : BddAbove (Set.range (fun j : ℕ => e (n+1+j))) :=
    ⟨L, by rintro _ ⟨j,rfl⟩; exact hb _⟩
  have leT (j : ℕ) : e (n+1+j) ≤ T := le_ciSup bd j
  have hT : 0 ≤ T := (he _).trans (leT 0)
  have hi : T ≤ q * (max (e n) T + T + T) := by
    refine ciSup_le fun j => ?_
    rw [show n+1+j = n+j+1 by omega]
    apply (ht _).trans
    apply mul_le_mul_of_nonneg_left _ hq
    refine add_le_add (add_le_add ?_ ?_) ?_
    · cases j with
      | zero => exact le_max_left _ _
      | succ j =>
        rw [show n+(j+1) = n+1+j by omega]
        exact (leT j).trans (le_max_right _ _)
    · rw [show n+j+1 = n+1+j by omega]
      exact leT j
    · rw [show n+j+2 = n+1+(j+1) by omega]
      exact leT (j+1)
  have hd : T ≤ e n := by
    by_contra! h
    rw [max_eq_right h.le] at hi
    nlinarith [he n, mul_le_mul_of_nonneg_right hs hT]
  rw [max_eq_left hd] at hi
  exact (leT 0).trans (by nlinarith [mul_le_mul_of_nonneg_right hs hT])

theorem geometric_transfer (he : ∀ j, 0 ≤ e j) (hb : ∀ j, e j ≤ L)
    (hq : 0 ≤ q) (hs : q ≤ 1 / 4)
    (ht : ∀ j, e (j+1) ≤ q * (e j + e (j+1) + e (j+2))) (n : ℕ) :
    e n ≤ (2*q)^n * e 0 := by
  induction n with
  | zero => simp
  | succ j ih =>
    refine (transfer he hb hq hs ht j).trans ?_
    rw [pow_succ', mul_assoc (2*q)]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

theorem leakage_sum (he : ∀ j, 0 ≤ e j) (hb : ∀ j, e j ≤ L)
    (hq : 0 ≤ q) (hs : q ≤ 1 / 4)
    (ht : ∀ j, e (j+1) ≤ q * (e j + e (j+1) + e (j+2))) (m : ℕ) :
    (∑ j ∈ Finset.range m, Real.sqrt 2 ^ j * e (j+1)) ≤
       2*q * e 0 / (1 - Real.sqrt 2 * (2*q)) := by
  let r := Real.sqrt 2 * (2*q)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r < 1 := by
    have hx : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    unfold r
    nlinarith [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg 2)]
  have hsum : (∑ j ∈ Finset.range m, r^j) ≤ 1 / (1-r) := by
    rw [le_div_iff₀ (sub_pos.mpr hr'), geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  calc
    _ ≤ ∑ j ∈ Finset.range m, (2*q*e 0) * r^j := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine (mul_le_mul_of_nonneg_left (geometric_transfer he hb hq hs ht (j+1))
        (by positivity : 0 ≤ Real.sqrt 2 ^ j)).trans_eq ?_
      rw [show r = Real.sqrt 2 * (2*q) from rfl, mul_pow, pow_succ]
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum (mul_nonneg (by positivity : 0 ≤ 2*q)
        (he 0))).trans_eq (by rw [mul_one_div])

variable {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]

/-- If the prescribed exterior at the initial site can be detected
inside Q, an exponentially decaying transfer bound lets us retain a
strictly positive amplitude after any finite number of steps. -/
theorem vacuum_transfer {Q : E} {P X : ℕ → E} (hQ : ‖Q‖ ≤ 1)
    (hP : ∀ j, ‖P (j+1)‖ ≤ 1) (hX : ∀ j, ‖X j‖ ≤ 1)
    (hstep : ∀ j, star (P j) * P j = star (P (j+1)) * P (j+1) +
      star (P (j+1) * X j) * (P (j+1) * X j))
    (he : ∀ j, 0 ≤ e j) (hb : ∀ j, e j ≤ L)
    (hq : 0 ≤ q) (hs : q ≤ 1 / 4)
    (ht : ∀ j, e (j+1) ≤ q * (e j + e (j+1) + e (j+2)))
    (hx : ∀ j, leakage Q (X j) ≤ e (j+1)) (m : ℕ) :
    ‖P 0 * Q‖ - 2*q*e 0 / (1 - Real.sqrt 2 * (2*q)) ≤
      Real.sqrt 2 ^ m * ‖P m * Q‖ := by
  rw [sub_le_iff_le_add]
  refine (vacuum_prefix hQ hP hX hstep m).trans (add_le_add le_rfl ?_)
  refine le_trans ?_ (leakage_sum he hb hq hs ht m)
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j) (by positivity)

end Mbl.Grain
